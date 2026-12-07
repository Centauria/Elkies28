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
/-- Fully split scalar CSR row 134546, above 54541. -/
theorem row_134546 : ordinaryPi (FullData.A.row (134546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 54541) := ⟨Elkies28.K28R027.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134546 : Fin 149155) 54541
    Elkies28.K28R027.datum049.translatedRoot Elkies28.K28R027.datum050.translatedRoot Elkies28.K28R027.datum051.translatedRoot
    Elkies28.K28R027.datum049.exponent Elkies28.K28R027.datum050.exponent Elkies28.K28R027.datum051.exponent
    Elkies28.K28R027.datum049.root Elkies28.K28R027.datum050.root Elkies28.K28R027.datum051.root
    5466 5467 5468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum049 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum049 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum050 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum050 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum051 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum051 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134546) =
      [(5466, 2), (5467, 2), (5468, 2)])

/-- Fully split scalar CSR row 134547, above 54547. -/
theorem row_134547 : ordinaryPi (FullData.A.row (134547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 54547) := ⟨Elkies28.K28R027.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134547 : Fin 149155) 54547
    Elkies28.K28R027.datum052.translatedRoot Elkies28.K28R027.datum053.translatedRoot Elkies28.K28R027.datum054.translatedRoot
    Elkies28.K28R027.datum052.exponent Elkies28.K28R027.datum053.exponent Elkies28.K28R027.datum054.exponent
    Elkies28.K28R027.datum052.root Elkies28.K28R027.datum053.root Elkies28.K28R027.datum054.root
    5469 5470 5471
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum052 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum052 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum053 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum053 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum054 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum054 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5471, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134547) =
      [(5469, 2), (5470, 2), (5471, 2)])

/-- Fully split scalar CSR row 134548, above 54709. -/
theorem row_134548 : ordinaryPi (FullData.A.row (134548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 54709) := ⟨Elkies28.K28R027.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134548 : Fin 149155) 54709
    Elkies28.K28R027.datum065.translatedRoot Elkies28.K28R027.datum066.translatedRoot Elkies28.K28R027.datum067.translatedRoot
    Elkies28.K28R027.datum065.exponent Elkies28.K28R027.datum066.exponent Elkies28.K28R027.datum067.exponent
    Elkies28.K28R027.datum065.root Elkies28.K28R027.datum066.root Elkies28.K28R027.datum067.root
    5482 5483 5484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum065 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum065 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum066 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum066 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum067 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum067 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134548) =
      [(5482, 2), (5483, 2), (5484, 2)])

/-- Fully split scalar CSR row 134549, above 54713. -/
theorem row_134549 : ordinaryPi (FullData.A.row (134549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 54713) := ⟨Elkies28.K28R027.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134549 : Fin 149155) 54713
    Elkies28.K28R027.datum068.translatedRoot Elkies28.K28R027.datum069.translatedRoot Elkies28.K28R027.datum070.translatedRoot
    Elkies28.K28R027.datum068.exponent Elkies28.K28R027.datum069.exponent Elkies28.K28R027.datum070.exponent
    Elkies28.K28R027.datum068.root Elkies28.K28R027.datum069.root Elkies28.K28R027.datum070.root
    5485 5486 5487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum068 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum068 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum069 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum069 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum070 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum070 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134549) =
      [(5485, 2), (5486, 2), (5487, 2)])

/-- Fully split scalar CSR row 134550, above 54881. -/
theorem row_134550 : ordinaryPi (FullData.A.row (134550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 54881) := ⟨Elkies28.K28R027.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134550 : Fin 149155) 54881
    Elkies28.K28R027.datum081.translatedRoot Elkies28.K28R027.datum082.translatedRoot Elkies28.K28R027.datum083.translatedRoot
    Elkies28.K28R027.datum081.exponent Elkies28.K28R027.datum082.exponent Elkies28.K28R027.datum083.exponent
    Elkies28.K28R027.datum081.root Elkies28.K28R027.datum082.root Elkies28.K28R027.datum083.root
    5498 5499 5500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum081 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum081 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum082 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum082 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum083 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum083 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134550) =
      [(5498, 2), (5499, 2), (5500, 2)])

/-- Fully split scalar CSR row 134551, above 54907. -/
theorem row_134551 : ordinaryPi (FullData.A.row (134551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 54907) := ⟨Elkies28.K28R027.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134551 : Fin 149155) 54907
    Elkies28.K28R027.datum084.translatedRoot Elkies28.K28R027.datum085.translatedRoot Elkies28.K28R027.datum086.translatedRoot
    Elkies28.K28R027.datum084.exponent Elkies28.K28R027.datum085.exponent Elkies28.K28R027.datum086.exponent
    Elkies28.K28R027.datum084.root Elkies28.K28R027.datum085.root Elkies28.K28R027.datum086.root
    5501 5502 5503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum084 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum084 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum085 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum085 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum086 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum086 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134551) =
      [(5501, 2), (5502, 2), (5503, 2)])

/-- Fully split scalar CSR row 134552, above 54959. -/
theorem row_134552 : ordinaryPi (FullData.A.row (134552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 54959) := ⟨Elkies28.K28R027.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134552 : Fin 149155) 54959
    Elkies28.K28R027.datum089.translatedRoot Elkies28.K28R027.datum090.translatedRoot Elkies28.K28R027.datum091.translatedRoot
    Elkies28.K28R027.datum089.exponent Elkies28.K28R027.datum090.exponent Elkies28.K28R027.datum091.exponent
    Elkies28.K28R027.datum089.root Elkies28.K28R027.datum090.root Elkies28.K28R027.datum091.root
    5506 5507 5508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum089 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum089 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum090 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum090 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum091 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum091 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134552) =
      [(5506, 2), (5507, 2), (5508, 2)])

/-- Fully split scalar CSR row 134553, above 55009. -/
theorem row_134553 : ordinaryPi (FullData.A.row (134553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55009) := ⟨Elkies28.K28R027.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134553 : Fin 149155) 55009
    Elkies28.K28R027.datum094.translatedRoot Elkies28.K28R027.datum095.translatedRoot Elkies28.K28R027.datum096.translatedRoot
    Elkies28.K28R027.datum094.exponent Elkies28.K28R027.datum095.exponent Elkies28.K28R027.datum096.exponent
    Elkies28.K28R027.datum094.root Elkies28.K28R027.datum095.root Elkies28.K28R027.datum096.root
    5511 5512 5513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum094 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum094 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum095 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum095 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum096 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum096 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134553) =
      [(5511, 2), (5512, 2), (5513, 2)])

/-- Fully split scalar CSR row 134554, above 55049. -/
theorem row_134554 : ordinaryPi (FullData.A.row (134554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55049) := ⟨Elkies28.K28R027.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134554 : Fin 149155) 55049
    Elkies28.K28R027.datum098.translatedRoot Elkies28.K28R027.datum099.translatedRoot Elkies28.K28R027.datum100.translatedRoot
    Elkies28.K28R027.datum098.exponent Elkies28.K28R027.datum099.exponent Elkies28.K28R027.datum100.exponent
    Elkies28.K28R027.datum098.root Elkies28.K28R027.datum099.root Elkies28.K28R027.datum100.root
    5515 5516 5517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum098 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum098 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum099 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum099 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum100 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum100 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134554) =
      [(5515, 2), (5516, 2), (5517, 2)])

/-- Fully split scalar CSR row 134555, above 55117. -/
theorem row_134555 : ordinaryPi (FullData.A.row (134555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55117) := ⟨Elkies28.K28R027.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134555 : Fin 149155) 55117
    Elkies28.K28R027.datum103.translatedRoot Elkies28.K28R027.datum104.translatedRoot Elkies28.K28R027.datum105.translatedRoot
    Elkies28.K28R027.datum103.exponent Elkies28.K28R027.datum104.exponent Elkies28.K28R027.datum105.exponent
    Elkies28.K28R027.datum103.root Elkies28.K28R027.datum104.root Elkies28.K28R027.datum105.root
    5520 5521 5522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum103 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum103 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum104 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum104 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum105 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum105 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134555) =
      [(5520, 2), (5521, 2), (5522, 2)])

/-- Fully split scalar CSR row 134556, above 55127. -/
theorem row_134556 : ordinaryPi (FullData.A.row (134556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55127) := ⟨Elkies28.K28R027.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134556 : Fin 149155) 55127
    Elkies28.K28R027.datum106.translatedRoot Elkies28.K28R027.datum107.translatedRoot Elkies28.K28R027.datum108.translatedRoot
    Elkies28.K28R027.datum106.exponent Elkies28.K28R027.datum107.exponent Elkies28.K28R027.datum108.exponent
    Elkies28.K28R027.datum106.root Elkies28.K28R027.datum107.root Elkies28.K28R027.datum108.root
    5523 5524 5525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum106 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum106 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum107 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum107 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum108 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum108 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134556) =
      [(5523, 2), (5524, 2), (5525, 2)])

/-- Fully split scalar CSR row 134557, above 55147. -/
theorem row_134557 : ordinaryPi (FullData.A.row (134557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55147) := ⟨Elkies28.K28R027.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134557 : Fin 149155) 55147
    Elkies28.K28R027.datum109.translatedRoot Elkies28.K28R027.datum110.translatedRoot Elkies28.K28R027.datum111.translatedRoot
    Elkies28.K28R027.datum109.exponent Elkies28.K28R027.datum110.exponent Elkies28.K28R027.datum111.exponent
    Elkies28.K28R027.datum109.root Elkies28.K28R027.datum110.root Elkies28.K28R027.datum111.root
    5526 5527 5528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum109 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum109 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum110 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum110 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum111 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum111 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134557) =
      [(5526, 2), (5527, 2), (5528, 2)])

/-- Fully split scalar CSR row 134558, above 55163. -/
theorem row_134558 : ordinaryPi (FullData.A.row (134558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55163) := ⟨Elkies28.K28R027.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134558 : Fin 149155) 55163
    Elkies28.K28R027.datum112.translatedRoot Elkies28.K28R027.datum113.translatedRoot Elkies28.K28R027.datum114.translatedRoot
    Elkies28.K28R027.datum112.exponent Elkies28.K28R027.datum113.exponent Elkies28.K28R027.datum114.exponent
    Elkies28.K28R027.datum112.root Elkies28.K28R027.datum113.root Elkies28.K28R027.datum114.root
    5529 5530 5531
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum112 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum112 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum113 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum113 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum114 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum114 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5531, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134558) =
      [(5529, 2), (5530, 2), (5531, 2)])

/-- Fully split scalar CSR row 134559, above 55243. -/
theorem row_134559 : ordinaryPi (FullData.A.row (134559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55243) := ⟨Elkies28.K28R027.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134559 : Fin 149155) 55243
    Elkies28.K28R027.datum120.translatedRoot Elkies28.K28R027.datum121.translatedRoot Elkies28.K28R027.datum122.translatedRoot
    Elkies28.K28R027.datum120.exponent Elkies28.K28R027.datum121.exponent Elkies28.K28R027.datum122.exponent
    Elkies28.K28R027.datum120.root Elkies28.K28R027.datum121.root Elkies28.K28R027.datum122.root
    5537 5538 5539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum120 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum120 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum121 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum121 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum122 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum122 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134559) =
      [(5537, 2), (5538, 2), (5539, 2)])

/-- Fully split scalar CSR row 134560, above 55249. -/
theorem row_134560 : ordinaryPi (FullData.A.row (134560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55249) := ⟨Elkies28.K28R027.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134560 : Fin 149155) 55249
    Elkies28.K28R027.datum123.translatedRoot Elkies28.K28R027.datum124.translatedRoot Elkies28.K28R027.datum125.translatedRoot
    Elkies28.K28R027.datum123.exponent Elkies28.K28R027.datum124.exponent Elkies28.K28R027.datum125.exponent
    Elkies28.K28R027.datum123.root Elkies28.K28R027.datum124.root Elkies28.K28R027.datum125.root
    5540 5541 5542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum123 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum123 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum124 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum124 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum125 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum125 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134560) =
      [(5540, 2), (5541, 2), (5542, 2)])

/-- Fully split scalar CSR row 134561, above 55259. -/
theorem row_134561 : ordinaryPi (FullData.A.row (134561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55259) := ⟨Elkies28.K28R027.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134561 : Fin 149155) 55259
    Elkies28.K28R027.datum126.translatedRoot Elkies28.K28R027.datum127.translatedRoot Elkies28.K28R027.datum128.translatedRoot
    Elkies28.K28R027.datum126.exponent Elkies28.K28R027.datum127.exponent Elkies28.K28R027.datum128.exponent
    Elkies28.K28R027.datum126.root Elkies28.K28R027.datum127.root Elkies28.K28R027.datum128.root
    5543 5544 5545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum126 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum126 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum127 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum127 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum128 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum128 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134561) =
      [(5543, 2), (5544, 2), (5545, 2)])

/-- Fully split scalar CSR row 134562, above 55313. -/
theorem row_134562 : ordinaryPi (FullData.A.row (134562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55313) := ⟨Elkies28.K28R027.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134562 : Fin 149155) 55313
    Elkies28.K28R027.datum129.translatedRoot Elkies28.K28R027.datum130.translatedRoot Elkies28.K28R027.datum131.translatedRoot
    Elkies28.K28R027.datum129.exponent Elkies28.K28R027.datum130.exponent Elkies28.K28R027.datum131.exponent
    Elkies28.K28R027.datum129.root Elkies28.K28R027.datum130.root Elkies28.K28R027.datum131.root
    5546 5547 5548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum129 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum129 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum130 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum130 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum131 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum131 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134562) =
      [(5546, 2), (5547, 2), (5548, 2)])

/-- Fully split scalar CSR row 134563, above 55337. -/
theorem row_134563 : ordinaryPi (FullData.A.row (134563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55337) := ⟨Elkies28.K28R027.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134563 : Fin 149155) 55337
    Elkies28.K28R027.datum132.translatedRoot Elkies28.K28R027.datum133.translatedRoot Elkies28.K28R027.datum134.translatedRoot
    Elkies28.K28R027.datum132.exponent Elkies28.K28R027.datum133.exponent Elkies28.K28R027.datum134.exponent
    Elkies28.K28R027.datum132.root Elkies28.K28R027.datum133.root Elkies28.K28R027.datum134.root
    5549 5550 5551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum132 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum132 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum133 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum133 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum134 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum134 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134563) =
      [(5549, 2), (5550, 2), (5551, 2)])

/-- Fully split scalar CSR row 134564, above 55457. -/
theorem row_134564 : ordinaryPi (FullData.A.row (134564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55457) := ⟨Elkies28.K28R027.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134564 : Fin 149155) 55457
    Elkies28.K28R027.datum140.translatedRoot Elkies28.K28R027.datum141.translatedRoot Elkies28.K28R027.datum142.translatedRoot
    Elkies28.K28R027.datum140.exponent Elkies28.K28R027.datum141.exponent Elkies28.K28R027.datum142.exponent
    Elkies28.K28R027.datum140.root Elkies28.K28R027.datum141.root Elkies28.K28R027.datum142.root
    5557 5558 5559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum140 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum140 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum141 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum141 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum142 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum142 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134564) =
      [(5557, 2), (5558, 2), (5559, 2)])

/-- Fully split scalar CSR row 134565, above 55603. -/
theorem row_134565 : ordinaryPi (FullData.A.row (134565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55603) := ⟨Elkies28.K28R027.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134565 : Fin 149155) 55603
    Elkies28.K28R027.datum149.translatedRoot Elkies28.K28R027.datum150.translatedRoot Elkies28.K28R027.datum151.translatedRoot
    Elkies28.K28R027.datum149.exponent Elkies28.K28R027.datum150.exponent Elkies28.K28R027.datum151.exponent
    Elkies28.K28R027.datum149.root Elkies28.K28R027.datum150.root Elkies28.K28R027.datum151.root
    5566 5567 5568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum149 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum149 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum150 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum150 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum151 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum151 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134565) =
      [(5566, 2), (5567, 2), (5568, 2)])

/-- Fully split scalar CSR row 134566, above 55609. -/
theorem row_134566 : ordinaryPi (FullData.A.row (134566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55609) := ⟨Elkies28.K28R027.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134566 : Fin 149155) 55609
    Elkies28.K28R027.datum152.translatedRoot Elkies28.K28R027.datum153.translatedRoot Elkies28.K28R027.datum154.translatedRoot
    Elkies28.K28R027.datum152.exponent Elkies28.K28R027.datum153.exponent Elkies28.K28R027.datum154.exponent
    Elkies28.K28R027.datum152.root Elkies28.K28R027.datum153.root Elkies28.K28R027.datum154.root
    5569 5570 5571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum152 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum152 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum153 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum153 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum154 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum154 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134566) =
      [(5569, 2), (5570, 2), (5571, 2)])

/-- Fully split scalar CSR row 134567, above 55633. -/
theorem row_134567 : ordinaryPi (FullData.A.row (134567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55633) := ⟨Elkies28.K28R027.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134567 : Fin 149155) 55633
    Elkies28.K28R027.datum157.translatedRoot Elkies28.K28R027.datum158.translatedRoot Elkies28.K28R027.datum159.translatedRoot
    Elkies28.K28R027.datum157.exponent Elkies28.K28R027.datum158.exponent Elkies28.K28R027.datum159.exponent
    Elkies28.K28R027.datum157.root Elkies28.K28R027.datum158.root Elkies28.K28R027.datum159.root
    5574 5575 5576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum157 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum157 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum158 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum158 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum159 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum159 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134567) =
      [(5574, 2), (5575, 2), (5576, 2)])

/-- Fully split scalar CSR row 134568, above 55639. -/
theorem row_134568 : ordinaryPi (FullData.A.row (134568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55639) := ⟨Elkies28.K28R027.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134568 : Fin 149155) 55639
    Elkies28.K28R027.datum160.translatedRoot Elkies28.K28R027.datum161.translatedRoot Elkies28.K28R027.datum162.translatedRoot
    Elkies28.K28R027.datum160.exponent Elkies28.K28R027.datum161.exponent Elkies28.K28R027.datum162.exponent
    Elkies28.K28R027.datum160.root Elkies28.K28R027.datum161.root Elkies28.K28R027.datum162.root
    5577 5578 5579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum160 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum160 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum161 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum161 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum162 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum162 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134568) =
      [(5577, 2), (5578, 2), (5579, 2)])

/-- Fully split scalar CSR row 134569, above 55763. -/
theorem row_134569 : ordinaryPi (FullData.A.row (134569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55763) := ⟨Elkies28.K28R027.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134569 : Fin 149155) 55763
    Elkies28.K28R027.datum170.translatedRoot Elkies28.K28R027.datum171.translatedRoot Elkies28.K28R027.datum172.translatedRoot
    Elkies28.K28R027.datum170.exponent Elkies28.K28R027.datum171.exponent Elkies28.K28R027.datum172.exponent
    Elkies28.K28R027.datum170.root Elkies28.K28R027.datum171.root Elkies28.K28R027.datum172.root
    5587 5588 5589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum170 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum170 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum171 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum171 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum172 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum172 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134569) =
      [(5587, 2), (5588, 2), (5589, 2)])

/-- Fully split scalar CSR row 134570, above 55787. -/
theorem row_134570 : ordinaryPi (FullData.A.row (134570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55787) := ⟨Elkies28.K28R027.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134570 : Fin 149155) 55787
    Elkies28.K28R027.datum173.translatedRoot Elkies28.K28R027.datum174.translatedRoot Elkies28.K28R027.datum175.translatedRoot
    Elkies28.K28R027.datum173.exponent Elkies28.K28R027.datum174.exponent Elkies28.K28R027.datum175.exponent
    Elkies28.K28R027.datum173.root Elkies28.K28R027.datum174.root Elkies28.K28R027.datum175.root
    5590 5591 5592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum173 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum173 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum174 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum174 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum175 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum175 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134570) =
      [(5590, 2), (5591, 2), (5592, 2)])

/-- Fully split scalar CSR row 134571, above 55813. -/
theorem row_134571 : ordinaryPi (FullData.A.row (134571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55813) := ⟨Elkies28.K28R027.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134571 : Fin 149155) 55813
    Elkies28.K28R027.datum179.translatedRoot Elkies28.K28R027.datum180.translatedRoot Elkies28.K28R027.datum181.translatedRoot
    Elkies28.K28R027.datum179.exponent Elkies28.K28R027.datum180.exponent Elkies28.K28R027.datum181.exponent
    Elkies28.K28R027.datum179.root Elkies28.K28R027.datum180.root Elkies28.K28R027.datum181.root
    5596 5597 5598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum179 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum179 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum180 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum180 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum181 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum181 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134571) =
      [(5596, 2), (5597, 2), (5598, 2)])

/-- Fully split scalar CSR row 134572, above 55819. -/
theorem row_134572 : ordinaryPi (FullData.A.row (134572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55819) := ⟨Elkies28.K28R027.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134572 : Fin 149155) 55819
    Elkies28.K28R027.datum182.translatedRoot Elkies28.K28R027.datum183.translatedRoot Elkies28.K28R027.datum184.translatedRoot
    Elkies28.K28R027.datum182.exponent Elkies28.K28R027.datum183.exponent Elkies28.K28R027.datum184.exponent
    Elkies28.K28R027.datum182.root Elkies28.K28R027.datum183.root Elkies28.K28R027.datum184.root
    5599 5600 5601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum182 ∈ Elkies28.K28C027.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum182 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum183 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum183 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum184 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum184 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134572) =
      [(5599, 2), (5600, 2), (5601, 2)])

/-- Fully split scalar CSR row 134573, above 55871. -/
theorem row_134573 : ordinaryPi (FullData.A.row (134573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55871) := ⟨Elkies28.K28R027.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134573 : Fin 149155) 55871
    Elkies28.K28R027.datum188.translatedRoot Elkies28.K28R027.datum189.translatedRoot Elkies28.K28R027.datum190.translatedRoot
    Elkies28.K28R027.datum188.exponent Elkies28.K28R027.datum189.exponent Elkies28.K28R027.datum190.exponent
    Elkies28.K28R027.datum188.root Elkies28.K28R027.datum189.root Elkies28.K28R027.datum190.root
    5605 5606 5607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum188 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum188 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum189 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum189 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum190 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum190 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134573) =
      [(5605, 2), (5606, 2), (5607, 2)])

/-- Fully split scalar CSR row 134574, above 55889. -/
theorem row_134574 : ordinaryPi (FullData.A.row (134574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55889) := ⟨Elkies28.K28R027.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134574 : Fin 149155) 55889
    Elkies28.K28R027.datum191.translatedRoot Elkies28.K28R027.datum192.translatedRoot Elkies28.K28R027.datum193.translatedRoot
    Elkies28.K28R027.datum191.exponent Elkies28.K28R027.datum192.exponent Elkies28.K28R027.datum193.exponent
    Elkies28.K28R027.datum191.root Elkies28.K28R027.datum192.root Elkies28.K28R027.datum193.root
    5608 5609 5610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum191 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum191 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum192 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum192 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum193 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum193 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134574) =
      [(5608, 2), (5609, 2), (5610, 2)])

/-- Fully split scalar CSR row 134575, above 55933. -/
theorem row_134575 : ordinaryPi (FullData.A.row (134575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 55933) := ⟨Elkies28.K28R027.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134575 : Fin 149155) 55933
    Elkies28.K28R027.datum197.translatedRoot Elkies28.K28R027.datum198.translatedRoot Elkies28.K28R027.datum199.translatedRoot
    Elkies28.K28R027.datum197.exponent Elkies28.K28R027.datum198.exponent Elkies28.K28R027.datum199.exponent
    Elkies28.K28R027.datum197.root Elkies28.K28R027.datum198.root Elkies28.K28R027.datum199.root
    5614 5615 5616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum197 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum197 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum198 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum198 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum199 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum199 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134575) =
      [(5614, 2), (5615, 2), (5616, 2)])

/-- Fully split scalar CSR row 134576, above 56081. -/
theorem row_134576 : ordinaryPi (FullData.A.row (134576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56081) := ⟨Elkies28.K28R028.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134576 : Fin 149155) 56081
    Elkies28.K28R028.datum002.translatedRoot Elkies28.K28R028.datum003.translatedRoot Elkies28.K28R028.datum004.translatedRoot
    Elkies28.K28R028.datum002.exponent Elkies28.K28R028.datum003.exponent Elkies28.K28R028.datum004.exponent
    Elkies28.K28R028.datum002.root Elkies28.K28R028.datum003.root Elkies28.K28R028.datum004.root
    5619 5620 5621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum002 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum002 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum003 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum003 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum004 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum004 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134576) =
      [(5619, 2), (5620, 2), (5621, 2)])

/-- Fully split scalar CSR row 134577, above 56101. -/
theorem row_134577 : ordinaryPi (FullData.A.row (134577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56101) := ⟨Elkies28.K28R028.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134577 : Fin 149155) 56101
    Elkies28.K28R028.datum007.translatedRoot Elkies28.K28R028.datum008.translatedRoot Elkies28.K28R028.datum009.translatedRoot
    Elkies28.K28R028.datum007.exponent Elkies28.K28R028.datum008.exponent Elkies28.K28R028.datum009.exponent
    Elkies28.K28R028.datum007.root Elkies28.K28R028.datum008.root Elkies28.K28R028.datum009.root
    5624 5625 5626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum007 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum007 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum008 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum008 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum009 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum009 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134577) =
      [(5624, 2), (5625, 2), (5626, 2)])

/-- Fully split scalar CSR row 134578, above 56131. -/
theorem row_134578 : ordinaryPi (FullData.A.row (134578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56131) := ⟨Elkies28.K28R028.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134578 : Fin 149155) 56131
    Elkies28.K28R028.datum012.translatedRoot Elkies28.K28R028.datum013.translatedRoot Elkies28.K28R028.datum014.translatedRoot
    Elkies28.K28R028.datum012.exponent Elkies28.K28R028.datum013.exponent Elkies28.K28R028.datum014.exponent
    Elkies28.K28R028.datum012.root Elkies28.K28R028.datum013.root Elkies28.K28R028.datum014.root
    5629 5630 5631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum012 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum012 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum013 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum013 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum014 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum014 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134578) =
      [(5629, 2), (5630, 2), (5631, 2)])

/-- Fully split scalar CSR row 134579, above 56179. -/
theorem row_134579 : ordinaryPi (FullData.A.row (134579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56179) := ⟨Elkies28.K28R028.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134579 : Fin 149155) 56179
    Elkies28.K28R028.datum016.translatedRoot Elkies28.K28R028.datum017.translatedRoot Elkies28.K28R028.datum018.translatedRoot
    Elkies28.K28R028.datum016.exponent Elkies28.K28R028.datum017.exponent Elkies28.K28R028.datum018.exponent
    Elkies28.K28R028.datum016.root Elkies28.K28R028.datum017.root Elkies28.K28R028.datum018.root
    5633 5634 5635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum016 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum016 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum017 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum017 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum018 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum018 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134579) =
      [(5633, 2), (5634, 2), (5635, 2)])

/-- Fully split scalar CSR row 134580, above 56209. -/
theorem row_134580 : ordinaryPi (FullData.A.row (134580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56209) := ⟨Elkies28.K28R028.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134580 : Fin 149155) 56209
    Elkies28.K28R028.datum021.translatedRoot Elkies28.K28R028.datum022.translatedRoot Elkies28.K28R028.datum023.translatedRoot
    Elkies28.K28R028.datum021.exponent Elkies28.K28R028.datum022.exponent Elkies28.K28R028.datum023.exponent
    Elkies28.K28R028.datum021.root Elkies28.K28R028.datum022.root Elkies28.K28R028.datum023.root
    5638 5639 5640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum021 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum021 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum022 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum022 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum023 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum023 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134580) =
      [(5638, 2), (5639, 2), (5640, 2)])

/-- Fully split scalar CSR row 134581, above 56263. -/
theorem row_134581 : ordinaryPi (FullData.A.row (134581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56263) := ⟨Elkies28.K28R028.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134581 : Fin 149155) 56263
    Elkies28.K28R028.datum027.translatedRoot Elkies28.K28R028.datum028.translatedRoot Elkies28.K28R028.datum029.translatedRoot
    Elkies28.K28R028.datum027.exponent Elkies28.K28R028.datum028.exponent Elkies28.K28R028.datum029.exponent
    Elkies28.K28R028.datum027.root Elkies28.K28R028.datum028.root Elkies28.K28R028.datum029.root
    5644 5645 5646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum027 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum027 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum028 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum028 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum029 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum029 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134581) =
      [(5644, 2), (5645, 2), (5646, 2)])

/-- Fully split scalar CSR row 134582, above 56267. -/
theorem row_134582 : ordinaryPi (FullData.A.row (134582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56267) := ⟨Elkies28.K28R028.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134582 : Fin 149155) 56267
    Elkies28.K28R028.datum030.translatedRoot Elkies28.K28R028.datum031.translatedRoot Elkies28.K28R028.datum032.translatedRoot
    Elkies28.K28R028.datum030.exponent Elkies28.K28R028.datum031.exponent Elkies28.K28R028.datum032.exponent
    Elkies28.K28R028.datum030.root Elkies28.K28R028.datum031.root Elkies28.K28R028.datum032.root
    5647 5648 5649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum030 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum030 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum031 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum031 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum032 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum032 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134582) =
      [(5647, 2), (5648, 2), (5649, 2)])

/-- Fully split scalar CSR row 134583, above 56269. -/
theorem row_134583 : ordinaryPi (FullData.A.row (134583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56269) := ⟨Elkies28.K28R028.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134583 : Fin 149155) 56269
    Elkies28.K28R028.datum033.translatedRoot Elkies28.K28R028.datum034.translatedRoot Elkies28.K28R028.datum035.translatedRoot
    Elkies28.K28R028.datum033.exponent Elkies28.K28R028.datum034.exponent Elkies28.K28R028.datum035.exponent
    Elkies28.K28R028.datum033.root Elkies28.K28R028.datum034.root Elkies28.K28R028.datum035.root
    5650 5651 5652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum033 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum033 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum034 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum034 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum035 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum035 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134583) =
      [(5650, 2), (5651, 2), (5652, 2)])

/-- Fully split scalar CSR row 134584, above 56311. -/
theorem row_134584 : ordinaryPi (FullData.A.row (134584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56311) := ⟨Elkies28.K28R028.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134584 : Fin 149155) 56311
    Elkies28.K28R028.datum037.translatedRoot Elkies28.K28R028.datum038.translatedRoot Elkies28.K28R028.datum039.translatedRoot
    Elkies28.K28R028.datum037.exponent Elkies28.K28R028.datum038.exponent Elkies28.K28R028.datum039.exponent
    Elkies28.K28R028.datum037.root Elkies28.K28R028.datum038.root Elkies28.K28R028.datum039.root
    5654 5655 5656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum037 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum037 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum038 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum038 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum039 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum039 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134584) =
      [(5654, 2), (5655, 2), (5656, 2)])

/-- Fully split scalar CSR row 134585, above 56369. -/
theorem row_134585 : ordinaryPi (FullData.A.row (134585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56369) := ⟨Elkies28.K28R028.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134585 : Fin 149155) 56369
    Elkies28.K28R028.datum041.translatedRoot Elkies28.K28R028.datum042.translatedRoot Elkies28.K28R028.datum043.translatedRoot
    Elkies28.K28R028.datum041.exponent Elkies28.K28R028.datum042.exponent Elkies28.K28R028.datum043.exponent
    Elkies28.K28R028.datum041.root Elkies28.K28R028.datum042.root Elkies28.K28R028.datum043.root
    5658 5659 5660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum041 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum041 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum042 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum042 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum043 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum043 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134585) =
      [(5658, 2), (5659, 2), (5660, 2)])

/-- Fully split scalar CSR row 134586, above 56417. -/
theorem row_134586 : ordinaryPi (FullData.A.row (134586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56417) := ⟨Elkies28.K28R028.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134586 : Fin 149155) 56417
    Elkies28.K28R028.datum046.translatedRoot Elkies28.K28R028.datum047.translatedRoot Elkies28.K28R028.datum048.translatedRoot
    Elkies28.K28R028.datum046.exponent Elkies28.K28R028.datum047.exponent Elkies28.K28R028.datum048.exponent
    Elkies28.K28R028.datum046.root Elkies28.K28R028.datum047.root Elkies28.K28R028.datum048.root
    5663 5664 5665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum046 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum046 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum047 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum047 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum048 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum048 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134586) =
      [(5663, 2), (5664, 2), (5665, 2)])

/-- Fully split scalar CSR row 134587, above 56453. -/
theorem row_134587 : ordinaryPi (FullData.A.row (134587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56453) := ⟨Elkies28.K28R028.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134587 : Fin 149155) 56453
    Elkies28.K28R028.datum049.translatedRoot Elkies28.K28R028.datum050.translatedRoot Elkies28.K28R028.datum051.translatedRoot
    Elkies28.K28R028.datum049.exponent Elkies28.K28R028.datum050.exponent Elkies28.K28R028.datum051.exponent
    Elkies28.K28R028.datum049.root Elkies28.K28R028.datum050.root Elkies28.K28R028.datum051.root
    5666 5667 5668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum049 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum049 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum050 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum050 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum051 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum051 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134587) =
      [(5666, 2), (5667, 2), (5668, 2)])

/-- Fully split scalar CSR row 134588, above 56597. -/
theorem row_134588 : ordinaryPi (FullData.A.row (134588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56597) := ⟨Elkies28.K28R028.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134588 : Fin 149155) 56597
    Elkies28.K28R028.datum060.translatedRoot Elkies28.K28R028.datum061.translatedRoot Elkies28.K28R028.datum062.translatedRoot
    Elkies28.K28R028.datum060.exponent Elkies28.K28R028.datum061.exponent Elkies28.K28R028.datum062.exponent
    Elkies28.K28R028.datum060.root Elkies28.K28R028.datum061.root Elkies28.K28R028.datum062.root
    5677 5678 5679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum060 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum060 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum061 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum061 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum062 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum062 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134588) =
      [(5677, 2), (5678, 2), (5679, 2)])

/-- Fully split scalar CSR row 134589, above 56783. -/
theorem row_134589 : ordinaryPi (FullData.A.row (134589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56783) := ⟨Elkies28.K28R028.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134589 : Fin 149155) 56783
    Elkies28.K28R028.datum074.translatedRoot Elkies28.K28R028.datum075.translatedRoot Elkies28.K28R028.datum076.translatedRoot
    Elkies28.K28R028.datum074.exponent Elkies28.K28R028.datum075.exponent Elkies28.K28R028.datum076.exponent
    Elkies28.K28R028.datum074.root Elkies28.K28R028.datum075.root Elkies28.K28R028.datum076.root
    5691 5692 5693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum074 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum074 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum075 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum075 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum076 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum076 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134589) =
      [(5691, 2), (5692, 2), (5693, 2)])

/-- Fully split scalar CSR row 134590, above 56929. -/
theorem row_134590 : ordinaryPi (FullData.A.row (134590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56929) := ⟨Elkies28.K28R028.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134590 : Fin 149155) 56929
    Elkies28.K28R028.datum087.translatedRoot Elkies28.K28R028.datum088.translatedRoot Elkies28.K28R028.datum089.translatedRoot
    Elkies28.K28R028.datum087.exponent Elkies28.K28R028.datum088.exponent Elkies28.K28R028.datum089.exponent
    Elkies28.K28R028.datum087.root Elkies28.K28R028.datum088.root Elkies28.K28R028.datum089.root
    5704 5705 5706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum087 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum087 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum088 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum088 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum089 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum089 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134590) =
      [(5704, 2), (5705, 2), (5706, 2)])

/-- Fully split scalar CSR row 134591, above 56951. -/
theorem row_134591 : ordinaryPi (FullData.A.row (134591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56951) := ⟨Elkies28.K28R028.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134591 : Fin 149155) 56951
    Elkies28.K28R028.datum091.translatedRoot Elkies28.K28R028.datum092.translatedRoot Elkies28.K28R028.datum093.translatedRoot
    Elkies28.K28R028.datum091.exponent Elkies28.K28R028.datum092.exponent Elkies28.K28R028.datum093.exponent
    Elkies28.K28R028.datum091.root Elkies28.K28R028.datum092.root Elkies28.K28R028.datum093.root
    5708 5709 5710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum091 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum091 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum092 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum092 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum093 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum093 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134591) =
      [(5708, 2), (5709, 2), (5710, 2)])

/-- Fully split scalar CSR row 134592, above 56993. -/
theorem row_134592 : ordinaryPi (FullData.A.row (134592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56993) := ⟨Elkies28.K28R028.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134592 : Fin 149155) 56993
    Elkies28.K28R028.datum096.translatedRoot Elkies28.K28R028.datum097.translatedRoot Elkies28.K28R028.datum098.translatedRoot
    Elkies28.K28R028.datum096.exponent Elkies28.K28R028.datum097.exponent Elkies28.K28R028.datum098.exponent
    Elkies28.K28R028.datum096.root Elkies28.K28R028.datum097.root Elkies28.K28R028.datum098.root
    5713 5714 5715
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum096 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum096 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum097 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum097 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum098 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum098 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5715, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134592) =
      [(5713, 2), (5714, 2), (5715, 2)])

/-- Fully split scalar CSR row 134593, above 56999. -/
theorem row_134593 : ordinaryPi (FullData.A.row (134593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 56999) := ⟨Elkies28.K28R028.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134593 : Fin 149155) 56999
    Elkies28.K28R028.datum099.translatedRoot Elkies28.K28R028.datum100.translatedRoot Elkies28.K28R028.datum101.translatedRoot
    Elkies28.K28R028.datum099.exponent Elkies28.K28R028.datum100.exponent Elkies28.K28R028.datum101.exponent
    Elkies28.K28R028.datum099.root Elkies28.K28R028.datum100.root Elkies28.K28R028.datum101.root
    5716 5717 5718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum099 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum099 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum100 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum100 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum101 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum101 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134593) =
      [(5716, 2), (5717, 2), (5718, 2)])

/-- Fully split scalar CSR row 134594, above 57097. -/
theorem row_134594 : ordinaryPi (FullData.A.row (134594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57097) := ⟨Elkies28.K28R028.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134594 : Fin 149155) 57097
    Elkies28.K28R028.datum106.translatedRoot Elkies28.K28R028.datum107.translatedRoot Elkies28.K28R028.datum108.translatedRoot
    Elkies28.K28R028.datum106.exponent Elkies28.K28R028.datum107.exponent Elkies28.K28R028.datum108.exponent
    Elkies28.K28R028.datum106.root Elkies28.K28R028.datum107.root Elkies28.K28R028.datum108.root
    5723 5724 5725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum106 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum106 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum107 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum107 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum108 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum108 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134594) =
      [(5723, 2), (5724, 2), (5725, 2)])

/-- Fully split scalar CSR row 134595, above 57283. -/
theorem row_134595 : ordinaryPi (FullData.A.row (134595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57283) := ⟨Elkies28.K28R028.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134595 : Fin 149155) 57283
    Elkies28.K28R028.datum120.translatedRoot Elkies28.K28R028.datum121.translatedRoot Elkies28.K28R028.datum122.translatedRoot
    Elkies28.K28R028.datum120.exponent Elkies28.K28R028.datum121.exponent Elkies28.K28R028.datum122.exponent
    Elkies28.K28R028.datum120.root Elkies28.K28R028.datum121.root Elkies28.K28R028.datum122.root
    5737 5738 5739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum120 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum120 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum121 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum121 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum122 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum122 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134595) =
      [(5737, 2), (5738, 2), (5739, 2)])

/-- Fully split scalar CSR row 134596, above 57347. -/
theorem row_134596 : ordinaryPi (FullData.A.row (134596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57347) := ⟨Elkies28.K28R028.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134596 : Fin 149155) 57347
    Elkies28.K28R028.datum125.translatedRoot Elkies28.K28R028.datum126.translatedRoot Elkies28.K28R028.datum127.translatedRoot
    Elkies28.K28R028.datum125.exponent Elkies28.K28R028.datum126.exponent Elkies28.K28R028.datum127.exponent
    Elkies28.K28R028.datum125.root Elkies28.K28R028.datum126.root Elkies28.K28R028.datum127.root
    5742 5743 5744
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum125 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum125 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum126 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum126 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum127 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum127 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5744, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134596) =
      [(5742, 2), (5743, 2), (5744, 2)])

/-- Fully split scalar CSR row 134597, above 57373. -/
theorem row_134597 : ordinaryPi (FullData.A.row (134597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57373) := ⟨Elkies28.K28R028.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134597 : Fin 149155) 57373
    Elkies28.K28R028.datum130.translatedRoot Elkies28.K28R028.datum131.translatedRoot Elkies28.K28R028.datum132.translatedRoot
    Elkies28.K28R028.datum130.exponent Elkies28.K28R028.datum131.exponent Elkies28.K28R028.datum132.exponent
    Elkies28.K28R028.datum130.root Elkies28.K28R028.datum131.root Elkies28.K28R028.datum132.root
    5747 5748 5749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum130 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum130 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum131 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum131 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum132 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum132 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134597) =
      [(5747, 2), (5748, 2), (5749, 2)])

/-- Fully split scalar CSR row 134598, above 57389. -/
theorem row_134598 : ordinaryPi (FullData.A.row (134598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57389) := ⟨Elkies28.K28R028.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134598 : Fin 149155) 57389
    Elkies28.K28R028.datum134.translatedRoot Elkies28.K28R028.datum135.translatedRoot Elkies28.K28R028.datum136.translatedRoot
    Elkies28.K28R028.datum134.exponent Elkies28.K28R028.datum135.exponent Elkies28.K28R028.datum136.exponent
    Elkies28.K28R028.datum134.root Elkies28.K28R028.datum135.root Elkies28.K28R028.datum136.root
    5751 5752 5753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum134 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum134 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum135 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum135 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum136 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum136 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134598) =
      [(5751, 2), (5752, 2), (5753, 2)])

/-- Fully split scalar CSR row 134599, above 57413. -/
theorem row_134599 : ordinaryPi (FullData.A.row (134599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57413) := ⟨Elkies28.K28R028.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134599 : Fin 149155) 57413
    Elkies28.K28R028.datum137.translatedRoot Elkies28.K28R028.datum138.translatedRoot Elkies28.K28R028.datum139.translatedRoot
    Elkies28.K28R028.datum137.exponent Elkies28.K28R028.datum138.exponent Elkies28.K28R028.datum139.exponent
    Elkies28.K28R028.datum137.root Elkies28.K28R028.datum138.root Elkies28.K28R028.datum139.root
    5754 5755 5756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum137 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum137 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum138 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum138 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum139 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum139 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134599) =
      [(5754, 2), (5755, 2), (5756, 2)])

/-- Fully split scalar CSR row 134600, above 57529. -/
theorem row_134600 : ordinaryPi (FullData.A.row (134600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57529) := ⟨Elkies28.K28R028.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134600 : Fin 149155) 57529
    Elkies28.K28R028.datum145.translatedRoot Elkies28.K28R028.datum146.translatedRoot Elkies28.K28R028.datum147.translatedRoot
    Elkies28.K28R028.datum145.exponent Elkies28.K28R028.datum146.exponent Elkies28.K28R028.datum147.exponent
    Elkies28.K28R028.datum145.root Elkies28.K28R028.datum146.root Elkies28.K28R028.datum147.root
    5762 5763 5764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum145 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum145 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum146 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum146 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum147 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum147 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134600) =
      [(5762, 2), (5763, 2), (5764, 2)])

/-- Fully split scalar CSR row 134601, above 57601. -/
theorem row_134601 : ordinaryPi (FullData.A.row (134601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57601) := ⟨Elkies28.K28R028.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134601 : Fin 149155) 57601
    Elkies28.K28R028.datum151.translatedRoot Elkies28.K28R028.datum152.translatedRoot Elkies28.K28R028.datum153.translatedRoot
    Elkies28.K28R028.datum151.exponent Elkies28.K28R028.datum152.exponent Elkies28.K28R028.datum153.exponent
    Elkies28.K28R028.datum151.root Elkies28.K28R028.datum152.root Elkies28.K28R028.datum153.root
    5768 5769 5770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum151 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum151 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum152 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum152 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum153 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum153 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134601) =
      [(5768, 2), (5769, 2), (5770, 2)])

/-- Fully split scalar CSR row 134602, above 57709. -/
theorem row_134602 : ordinaryPi (FullData.A.row (134602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57709) := ⟨Elkies28.K28R028.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134602 : Fin 149155) 57709
    Elkies28.K28R028.datum160.translatedRoot Elkies28.K28R028.datum161.translatedRoot Elkies28.K28R028.datum162.translatedRoot
    Elkies28.K28R028.datum160.exponent Elkies28.K28R028.datum161.exponent Elkies28.K28R028.datum162.exponent
    Elkies28.K28R028.datum160.root Elkies28.K28R028.datum161.root Elkies28.K28R028.datum162.root
    5777 5778 5779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum160 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum160 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum161 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum161 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum162 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum162 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134602) =
      [(5777, 2), (5778, 2), (5779, 2)])

/-- Fully split scalar CSR row 134603, above 57713. -/
theorem row_134603 : ordinaryPi (FullData.A.row (134603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57713) := ⟨Elkies28.K28R028.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134603 : Fin 149155) 57713
    Elkies28.K28R028.datum163.translatedRoot Elkies28.K28R028.datum164.translatedRoot Elkies28.K28R028.datum165.translatedRoot
    Elkies28.K28R028.datum163.exponent Elkies28.K28R028.datum164.exponent Elkies28.K28R028.datum165.exponent
    Elkies28.K28R028.datum163.root Elkies28.K28R028.datum164.root Elkies28.K28R028.datum165.root
    5780 5781 5782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum163 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum163 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum164 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum164 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum165 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum165 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134603) =
      [(5780, 2), (5781, 2), (5782, 2)])

/-- Fully split scalar CSR row 134604, above 57751. -/
theorem row_134604 : ordinaryPi (FullData.A.row (134604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57751) := ⟨Elkies28.K28R028.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134604 : Fin 149155) 57751
    Elkies28.K28R028.datum169.translatedRoot Elkies28.K28R028.datum170.translatedRoot Elkies28.K28R028.datum171.translatedRoot
    Elkies28.K28R028.datum169.exponent Elkies28.K28R028.datum170.exponent Elkies28.K28R028.datum171.exponent
    Elkies28.K28R028.datum169.root Elkies28.K28R028.datum170.root Elkies28.K28R028.datum171.root
    5786 5787 5788
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum169 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum169 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum170 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum170 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum171 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum171 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5788, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134604) =
      [(5786, 2), (5787, 2), (5788, 2)])

/-- Fully split scalar CSR row 134605, above 57793. -/
theorem row_134605 : ordinaryPi (FullData.A.row (134605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57793) := ⟨Elkies28.K28R028.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134605 : Fin 149155) 57793
    Elkies28.K28R028.datum174.translatedRoot Elkies28.K28R028.datum175.translatedRoot Elkies28.K28R028.datum176.translatedRoot
    Elkies28.K28R028.datum174.exponent Elkies28.K28R028.datum175.exponent Elkies28.K28R028.datum176.exponent
    Elkies28.K28R028.datum174.root Elkies28.K28R028.datum175.root Elkies28.K28R028.datum176.root
    5791 5792 5793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum174 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum174 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum175 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum175 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum176 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum176 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134605) =
      [(5791, 2), (5792, 2), (5793, 2)])

/-- Fully split scalar CSR row 134606, above 57809. -/
theorem row_134606 : ordinaryPi (FullData.A.row (134606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57809) := ⟨Elkies28.K28R028.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134606 : Fin 149155) 57809
    Elkies28.K28R028.datum177.translatedRoot Elkies28.K28R028.datum178.translatedRoot Elkies28.K28R028.datum179.translatedRoot
    Elkies28.K28R028.datum177.exponent Elkies28.K28R028.datum178.exponent Elkies28.K28R028.datum179.exponent
    Elkies28.K28R028.datum177.root Elkies28.K28R028.datum178.root Elkies28.K28R028.datum179.root
    5794 5795 5796
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum177 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum177 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum178 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum178 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum179 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum179 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5796, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134606) =
      [(5794, 2), (5795, 2), (5796, 2)])

/-- Fully split scalar CSR row 134607, above 57847. -/
theorem row_134607 : ordinaryPi (FullData.A.row (134607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57847) := ⟨Elkies28.K28R028.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134607 : Fin 149155) 57847
    Elkies28.K28R028.datum182.translatedRoot Elkies28.K28R028.datum183.translatedRoot Elkies28.K28R028.datum184.translatedRoot
    Elkies28.K28R028.datum182.exponent Elkies28.K28R028.datum183.exponent Elkies28.K28R028.datum184.exponent
    Elkies28.K28R028.datum182.root Elkies28.K28R028.datum183.root Elkies28.K28R028.datum184.root
    5799 5800 5801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum182 ∈ Elkies28.K28C028.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum182 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum183 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum183 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum184 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum184 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134607) =
      [(5799, 2), (5800, 2), (5801, 2)])

/-- Fully split scalar CSR row 134608, above 57853. -/
theorem row_134608 : ordinaryPi (FullData.A.row (134608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57853) := ⟨Elkies28.K28R028.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134608 : Fin 149155) 57853
    Elkies28.K28R028.datum185.translatedRoot Elkies28.K28R028.datum186.translatedRoot Elkies28.K28R028.datum187.translatedRoot
    Elkies28.K28R028.datum185.exponent Elkies28.K28R028.datum186.exponent Elkies28.K28R028.datum187.exponent
    Elkies28.K28R028.datum185.root Elkies28.K28R028.datum186.root Elkies28.K28R028.datum187.root
    5802 5803 5804
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum185 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum185 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum186 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum186 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum187 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum187 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5804, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134608) =
      [(5802, 2), (5803, 2), (5804, 2)])

/-- Fully split scalar CSR row 134609, above 57899. -/
theorem row_134609 : ordinaryPi (FullData.A.row (134609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57899) := ⟨Elkies28.K28R028.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134609 : Fin 149155) 57899
    Elkies28.K28R028.datum188.translatedRoot Elkies28.K28R028.datum189.translatedRoot Elkies28.K28R028.datum190.translatedRoot
    Elkies28.K28R028.datum188.exponent Elkies28.K28R028.datum189.exponent Elkies28.K28R028.datum190.exponent
    Elkies28.K28R028.datum188.root Elkies28.K28R028.datum189.root Elkies28.K28R028.datum190.root
    5805 5806 5807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum188 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum188 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum189 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum189 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum190 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum190 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134609) =
      [(5805, 2), (5806, 2), (5807, 2)])

/-- Fully split scalar CSR row 134610, above 57923. -/
theorem row_134610 : ordinaryPi (FullData.A.row (134610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 57923) := ⟨Elkies28.K28R028.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134610 : Fin 149155) 57923
    Elkies28.K28R028.datum191.translatedRoot Elkies28.K28R028.datum192.translatedRoot Elkies28.K28R028.datum193.translatedRoot
    Elkies28.K28R028.datum191.exponent Elkies28.K28R028.datum192.exponent Elkies28.K28R028.datum193.exponent
    Elkies28.K28R028.datum191.root Elkies28.K28R028.datum192.root Elkies28.K28R028.datum193.root
    5808 5809 5810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum191 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum191 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum192 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum192 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum193 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum193 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134610) =
      [(5808, 2), (5809, 2), (5810, 2)])

/-- Fully split scalar CSR row 134611, above 58031. -/
theorem row_134611 : ordinaryPi (FullData.A.row (134611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58031) := ⟨Elkies28.K28R028.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134611 : Fin 149155) 58031
    Elkies28.K28R028.datum196.translatedRoot Elkies28.K28R028.datum197.translatedRoot Elkies28.K28R028.datum198.translatedRoot
    Elkies28.K28R028.datum196.exponent Elkies28.K28R028.datum197.exponent Elkies28.K28R028.datum198.exponent
    Elkies28.K28R028.datum196.root Elkies28.K28R028.datum197.root Elkies28.K28R028.datum198.root
    5813 5814 5815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum196 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum196 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum197 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum197 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum198 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum198 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134611) =
      [(5813, 2), (5814, 2), (5815, 2)])

/-- Fully split scalar CSR row 134612, above 58271. -/
theorem row_134612 : ordinaryPi (FullData.A.row (134612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58271) := ⟨Elkies28.K28R029.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134612 : Fin 149155) 58271
    Elkies28.K28R029.datum014.translatedRoot Elkies28.K28R029.datum015.translatedRoot Elkies28.K28R029.datum016.translatedRoot
    Elkies28.K28R029.datum014.exponent Elkies28.K28R029.datum015.exponent Elkies28.K28R029.datum016.exponent
    Elkies28.K28R029.datum014.root Elkies28.K28R029.datum015.root Elkies28.K28R029.datum016.root
    5831 5832 5833
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum014 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum014 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum015 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum015 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum016 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum016 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5833, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134612) =
      [(5831, 2), (5832, 2), (5833, 2)])

/-- Fully split scalar CSR row 134613, above 58369. -/
theorem row_134613 : ordinaryPi (FullData.A.row (134613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58369) := ⟨Elkies28.K28R029.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134613 : Fin 149155) 58369
    Elkies28.K28R029.datum019.translatedRoot Elkies28.K28R029.datum020.translatedRoot Elkies28.K28R029.datum021.translatedRoot
    Elkies28.K28R029.datum019.exponent Elkies28.K28R029.datum020.exponent Elkies28.K28R029.datum021.exponent
    Elkies28.K28R029.datum019.root Elkies28.K28R029.datum020.root Elkies28.K28R029.datum021.root
    5836 5837 5838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum019 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum019 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum020 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum020 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum021 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum021 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134613) =
      [(5836, 2), (5837, 2), (5838, 2)])

/-- Fully split scalar CSR row 134614, above 58393. -/
theorem row_134614 : ordinaryPi (FullData.A.row (134614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58393) := ⟨Elkies28.K28R029.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134614 : Fin 149155) 58393
    Elkies28.K28R029.datum023.translatedRoot Elkies28.K28R029.datum024.translatedRoot Elkies28.K28R029.datum025.translatedRoot
    Elkies28.K28R029.datum023.exponent Elkies28.K28R029.datum024.exponent Elkies28.K28R029.datum025.exponent
    Elkies28.K28R029.datum023.root Elkies28.K28R029.datum024.root Elkies28.K28R029.datum025.root
    5840 5841 5842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum023 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum023 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum024 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum024 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum025 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum025 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134614) =
      [(5840, 2), (5841, 2), (5842, 2)])

/-- Fully split scalar CSR row 134615, above 58481. -/
theorem row_134615 : ordinaryPi (FullData.A.row (134615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58481) := ⟨Elkies28.K28R029.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134615 : Fin 149155) 58481
    Elkies28.K28R029.datum031.translatedRoot Elkies28.K28R029.datum032.translatedRoot Elkies28.K28R029.datum033.translatedRoot
    Elkies28.K28R029.datum031.exponent Elkies28.K28R029.datum032.exponent Elkies28.K28R029.datum033.exponent
    Elkies28.K28R029.datum031.root Elkies28.K28R029.datum032.root Elkies28.K28R029.datum033.root
    5848 5849 5850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum031 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum031 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum032 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum032 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum033 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum033 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134615) =
      [(5848, 2), (5849, 2), (5850, 2)])

/-- Fully split scalar CSR row 134616, above 58511. -/
theorem row_134616 : ordinaryPi (FullData.A.row (134616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58511) := ⟨Elkies28.K28R029.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134616 : Fin 149155) 58511
    Elkies28.K28R029.datum034.translatedRoot Elkies28.K28R029.datum035.translatedRoot Elkies28.K28R029.datum036.translatedRoot
    Elkies28.K28R029.datum034.exponent Elkies28.K28R029.datum035.exponent Elkies28.K28R029.datum036.exponent
    Elkies28.K28R029.datum034.root Elkies28.K28R029.datum035.root Elkies28.K28R029.datum036.root
    5851 5852 5853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum034 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum034 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum035 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum035 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum036 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum036 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134616) =
      [(5851, 2), (5852, 2), (5853, 2)])

/-- Fully split scalar CSR row 134617, above 58537. -/
theorem row_134617 : ordinaryPi (FullData.A.row (134617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58537) := ⟨Elkies28.K28R029.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134617 : Fin 149155) 58537
    Elkies28.K28R029.datum037.translatedRoot Elkies28.K28R029.datum038.translatedRoot Elkies28.K28R029.datum039.translatedRoot
    Elkies28.K28R029.datum037.exponent Elkies28.K28R029.datum038.exponent Elkies28.K28R029.datum039.exponent
    Elkies28.K28R029.datum037.root Elkies28.K28R029.datum038.root Elkies28.K28R029.datum039.root
    5854 5855 5856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum037 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum037 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum038 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum038 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum039 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum039 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134617) =
      [(5854, 2), (5855, 2), (5856, 2)])

/-- Fully split scalar CSR row 134618, above 58567. -/
theorem row_134618 : ordinaryPi (FullData.A.row (134618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58567) := ⟨Elkies28.K28R029.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134618 : Fin 149155) 58567
    Elkies28.K28R029.datum041.translatedRoot Elkies28.K28R029.datum042.translatedRoot Elkies28.K28R029.datum043.translatedRoot
    Elkies28.K28R029.datum041.exponent Elkies28.K28R029.datum042.exponent Elkies28.K28R029.datum043.exponent
    Elkies28.K28R029.datum041.root Elkies28.K28R029.datum042.root Elkies28.K28R029.datum043.root
    5858 5859 5860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum041 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum041 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum042 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum042 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum043 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum043 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134618) =
      [(5858, 2), (5859, 2), (5860, 2)])

/-- Fully split scalar CSR row 134619, above 58601. -/
theorem row_134619 : ordinaryPi (FullData.A.row (134619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58601) := ⟨Elkies28.K28R029.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134619 : Fin 149155) 58601
    Elkies28.K28R029.datum045.translatedRoot Elkies28.K28R029.datum046.translatedRoot Elkies28.K28R029.datum047.translatedRoot
    Elkies28.K28R029.datum045.exponent Elkies28.K28R029.datum046.exponent Elkies28.K28R029.datum047.exponent
    Elkies28.K28R029.datum045.root Elkies28.K28R029.datum046.root Elkies28.K28R029.datum047.root
    5862 5863 5864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum045 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum045 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum046 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum046 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum047 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum047 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134619) =
      [(5862, 2), (5863, 2), (5864, 2)])

/-- Fully split scalar CSR row 134620, above 58657. -/
theorem row_134620 : ordinaryPi (FullData.A.row (134620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58657) := ⟨Elkies28.K28R029.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134620 : Fin 149155) 58657
    Elkies28.K28R029.datum051.translatedRoot Elkies28.K28R029.datum052.translatedRoot Elkies28.K28R029.datum053.translatedRoot
    Elkies28.K28R029.datum051.exponent Elkies28.K28R029.datum052.exponent Elkies28.K28R029.datum053.exponent
    Elkies28.K28R029.datum051.root Elkies28.K28R029.datum052.root Elkies28.K28R029.datum053.root
    5868 5869 5870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum051 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum051 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum052 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum052 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum053 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum053 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134620) =
      [(5868, 2), (5869, 2), (5870, 2)])

/-- Fully split scalar CSR row 134621, above 58661. -/
theorem row_134621 : ordinaryPi (FullData.A.row (134621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58661) := ⟨Elkies28.K28R029.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134621 : Fin 149155) 58661
    Elkies28.K28R029.datum054.translatedRoot Elkies28.K28R029.datum055.translatedRoot Elkies28.K28R029.datum056.translatedRoot
    Elkies28.K28R029.datum054.exponent Elkies28.K28R029.datum055.exponent Elkies28.K28R029.datum056.exponent
    Elkies28.K28R029.datum054.root Elkies28.K28R029.datum055.root Elkies28.K28R029.datum056.root
    5871 5872 5873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum054 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum054 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum055 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum055 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum056 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum056 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134621) =
      [(5871, 2), (5872, 2), (5873, 2)])

/-- Fully split scalar CSR row 134622, above 58679. -/
theorem row_134622 : ordinaryPi (FullData.A.row (134622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58679) := ⟨Elkies28.K28R029.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134622 : Fin 149155) 58679
    Elkies28.K28R029.datum057.translatedRoot Elkies28.K28R029.datum058.translatedRoot Elkies28.K28R029.datum059.translatedRoot
    Elkies28.K28R029.datum057.exponent Elkies28.K28R029.datum058.exponent Elkies28.K28R029.datum059.exponent
    Elkies28.K28R029.datum057.root Elkies28.K28R029.datum058.root Elkies28.K28R029.datum059.root
    5874 5875 5876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum057 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum057 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum058 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum058 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum059 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum059 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134622) =
      [(5874, 2), (5875, 2), (5876, 2)])

/-- Fully split scalar CSR row 134623, above 58787. -/
theorem row_134623 : ordinaryPi (FullData.A.row (134623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58787) := ⟨Elkies28.K28R029.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134623 : Fin 149155) 58787
    Elkies28.K28R029.datum065.translatedRoot Elkies28.K28R029.datum066.translatedRoot Elkies28.K28R029.datum067.translatedRoot
    Elkies28.K28R029.datum065.exponent Elkies28.K28R029.datum066.exponent Elkies28.K28R029.datum067.exponent
    Elkies28.K28R029.datum065.root Elkies28.K28R029.datum066.root Elkies28.K28R029.datum067.root
    5882 5883 5884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum065 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum065 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum066 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum066 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum067 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum067 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134623) =
      [(5882, 2), (5883, 2), (5884, 2)])

/-- Fully split scalar CSR row 134624, above 58907. -/
theorem row_134624 : ordinaryPi (FullData.A.row (134624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58907) := ⟨Elkies28.K28R029.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134624 : Fin 149155) 58907
    Elkies28.K28R029.datum070.translatedRoot Elkies28.K28R029.datum071.translatedRoot Elkies28.K28R029.datum072.translatedRoot
    Elkies28.K28R029.datum070.exponent Elkies28.K28R029.datum071.exponent Elkies28.K28R029.datum072.exponent
    Elkies28.K28R029.datum070.root Elkies28.K28R029.datum071.root Elkies28.K28R029.datum072.root
    5887 5888 5889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum070 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum070 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum071 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum071 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum072 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum072 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134624) =
      [(5887, 2), (5888, 2), (5889, 2)])

/-- Fully split scalar CSR row 134625, above 58921. -/
theorem row_134625 : ordinaryPi (FullData.A.row (134625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58921) := ⟨Elkies28.K28R029.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134625 : Fin 149155) 58921
    Elkies28.K28R029.datum074.translatedRoot Elkies28.K28R029.datum075.translatedRoot Elkies28.K28R029.datum076.translatedRoot
    Elkies28.K28R029.datum074.exponent Elkies28.K28R029.datum075.exponent Elkies28.K28R029.datum076.exponent
    Elkies28.K28R029.datum074.root Elkies28.K28R029.datum075.root Elkies28.K28R029.datum076.root
    5891 5892 5893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum074 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum074 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum075 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum075 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum076 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum076 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134625) =
      [(5891, 2), (5892, 2), (5893, 2)])

/-- Fully split scalar CSR row 134626, above 58979. -/
theorem row_134626 : ordinaryPi (FullData.A.row (134626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 58979) := ⟨Elkies28.K28R029.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134626 : Fin 149155) 58979
    Elkies28.K28R029.datum081.translatedRoot Elkies28.K28R029.datum082.translatedRoot Elkies28.K28R029.datum083.translatedRoot
    Elkies28.K28R029.datum081.exponent Elkies28.K28R029.datum082.exponent Elkies28.K28R029.datum083.exponent
    Elkies28.K28R029.datum081.root Elkies28.K28R029.datum082.root Elkies28.K28R029.datum083.root
    5898 5899 5900
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum081 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum081 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum082 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum082 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum083 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum083 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5900, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134626) =
      [(5898, 2), (5899, 2), (5900, 2)])

/-- Fully split scalar CSR row 134627, above 59053. -/
theorem row_134627 : ordinaryPi (FullData.A.row (134627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59053) := ⟨Elkies28.K28R029.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134627 : Fin 149155) 59053
    Elkies28.K28R029.datum090.translatedRoot Elkies28.K28R029.datum091.translatedRoot Elkies28.K28R029.datum092.translatedRoot
    Elkies28.K28R029.datum090.exponent Elkies28.K28R029.datum091.exponent Elkies28.K28R029.datum092.exponent
    Elkies28.K28R029.datum090.root Elkies28.K28R029.datum091.root Elkies28.K28R029.datum092.root
    5907 5908 5909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum090 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum090 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum091 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum091 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum092 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum092 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134627) =
      [(5907, 2), (5908, 2), (5909, 2)])

/-- Fully split scalar CSR row 134628, above 59063. -/
theorem row_134628 : ordinaryPi (FullData.A.row (134628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59063) := ⟨Elkies28.K28R029.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134628 : Fin 149155) 59063
    Elkies28.K28R029.datum093.translatedRoot Elkies28.K28R029.datum094.translatedRoot Elkies28.K28R029.datum095.translatedRoot
    Elkies28.K28R029.datum093.exponent Elkies28.K28R029.datum094.exponent Elkies28.K28R029.datum095.exponent
    Elkies28.K28R029.datum093.root Elkies28.K28R029.datum094.root Elkies28.K28R029.datum095.root
    5910 5911 5912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum093 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum093 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum094 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum094 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum095 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum095 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134628) =
      [(5910, 2), (5911, 2), (5912, 2)])

/-- Fully split scalar CSR row 134629, above 59119. -/
theorem row_134629 : ordinaryPi (FullData.A.row (134629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59119) := ⟨Elkies28.K28R029.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134629 : Fin 149155) 59119
    Elkies28.K28R029.datum101.translatedRoot Elkies28.K28R029.datum102.translatedRoot Elkies28.K28R029.datum103.translatedRoot
    Elkies28.K28R029.datum101.exponent Elkies28.K28R029.datum102.exponent Elkies28.K28R029.datum103.exponent
    Elkies28.K28R029.datum101.root Elkies28.K28R029.datum102.root Elkies28.K28R029.datum103.root
    5918 5919 5920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum101 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum101 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum102 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum102 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum103 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum103 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134629) =
      [(5918, 2), (5919, 2), (5920, 2)])

/-- Fully split scalar CSR row 134630, above 59341. -/
theorem row_134630 : ordinaryPi (FullData.A.row (134630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59341) := ⟨Elkies28.K28R029.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134630 : Fin 149155) 59341
    Elkies28.K28R029.datum114.translatedRoot Elkies28.K28R029.datum115.translatedRoot Elkies28.K28R029.datum116.translatedRoot
    Elkies28.K28R029.datum114.exponent Elkies28.K28R029.datum115.exponent Elkies28.K28R029.datum116.exponent
    Elkies28.K28R029.datum114.root Elkies28.K28R029.datum115.root Elkies28.K28R029.datum116.root
    5931 5932 5933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum114 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum114 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum115 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum115 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum116 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum116 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134630) =
      [(5931, 2), (5932, 2), (5933, 2)])

/-- Fully split scalar CSR row 134631, above 59359. -/
theorem row_134631 : ordinaryPi (FullData.A.row (134631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59359) := ⟨Elkies28.K28R029.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134631 : Fin 149155) 59359
    Elkies28.K28R029.datum117.translatedRoot Elkies28.K28R029.datum118.translatedRoot Elkies28.K28R029.datum119.translatedRoot
    Elkies28.K28R029.datum117.exponent Elkies28.K28R029.datum118.exponent Elkies28.K28R029.datum119.exponent
    Elkies28.K28R029.datum117.root Elkies28.K28R029.datum118.root Elkies28.K28R029.datum119.root
    5934 5935 5936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum117 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum117 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum118 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum118 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum119 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum119 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134631) =
      [(5934, 2), (5935, 2), (5936, 2)])

/-- Fully split scalar CSR row 134632, above 59393. -/
theorem row_134632 : ordinaryPi (FullData.A.row (134632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59393) := ⟨Elkies28.K28R029.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134632 : Fin 149155) 59393
    Elkies28.K28R029.datum122.translatedRoot Elkies28.K28R029.datum123.translatedRoot Elkies28.K28R029.datum124.translatedRoot
    Elkies28.K28R029.datum122.exponent Elkies28.K28R029.datum123.exponent Elkies28.K28R029.datum124.exponent
    Elkies28.K28R029.datum122.root Elkies28.K28R029.datum123.root Elkies28.K28R029.datum124.root
    5939 5940 5941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum122 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum122 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum123 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum123 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum124 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum124 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134632) =
      [(5939, 2), (5940, 2), (5941, 2)])

/-- Fully split scalar CSR row 134633, above 59611. -/
theorem row_134633 : ordinaryPi (FullData.A.row (134633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59611) := ⟨Elkies28.K28R029.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134633 : Fin 149155) 59611
    Elkies28.K28R029.datum136.translatedRoot Elkies28.K28R029.datum137.translatedRoot Elkies28.K28R029.datum138.translatedRoot
    Elkies28.K28R029.datum136.exponent Elkies28.K28R029.datum137.exponent Elkies28.K28R029.datum138.exponent
    Elkies28.K28R029.datum136.root Elkies28.K28R029.datum137.root Elkies28.K28R029.datum138.root
    5953 5954 5955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum136 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum136 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum137 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum137 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum138 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum138 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134633) =
      [(5953, 2), (5954, 2), (5955, 2)])

/-- Fully split scalar CSR row 134634, above 59617. -/
theorem row_134634 : ordinaryPi (FullData.A.row (134634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59617) := ⟨Elkies28.K28R029.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134634 : Fin 149155) 59617
    Elkies28.K28R029.datum139.translatedRoot Elkies28.K28R029.datum140.translatedRoot Elkies28.K28R029.datum141.translatedRoot
    Elkies28.K28R029.datum139.exponent Elkies28.K28R029.datum140.exponent Elkies28.K28R029.datum141.exponent
    Elkies28.K28R029.datum139.root Elkies28.K28R029.datum140.root Elkies28.K28R029.datum141.root
    5956 5957 5958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum139 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum139 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum140 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum140 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum141 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum141 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134634) =
      [(5956, 2), (5957, 2), (5958, 2)])

/-- Fully split scalar CSR row 134635, above 59629. -/
theorem row_134635 : ordinaryPi (FullData.A.row (134635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59629) := ⟨Elkies28.K28R029.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134635 : Fin 149155) 59629
    Elkies28.K28R029.datum144.translatedRoot Elkies28.K28R029.datum145.translatedRoot Elkies28.K28R029.datum146.translatedRoot
    Elkies28.K28R029.datum144.exponent Elkies28.K28R029.datum145.exponent Elkies28.K28R029.datum146.exponent
    Elkies28.K28R029.datum144.root Elkies28.K28R029.datum145.root Elkies28.K28R029.datum146.root
    5961 5962 5963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum144 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum144 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum145 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum145 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum146 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum146 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134635) =
      [(5961, 2), (5962, 2), (5963, 2)])

/-- Fully split scalar CSR row 134636, above 59669. -/
theorem row_134636 : ordinaryPi (FullData.A.row (134636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59669) := ⟨Elkies28.K28R029.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134636 : Fin 149155) 59669
    Elkies28.K28R029.datum148.translatedRoot Elkies28.K28R029.datum149.translatedRoot Elkies28.K28R029.datum150.translatedRoot
    Elkies28.K28R029.datum148.exponent Elkies28.K28R029.datum149.exponent Elkies28.K28R029.datum150.exponent
    Elkies28.K28R029.datum148.root Elkies28.K28R029.datum149.root Elkies28.K28R029.datum150.root
    5965 5966 5967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum148 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum148 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum149 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum149 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum150 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum150 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134636) =
      [(5965, 2), (5966, 2), (5967, 2)])

/-- Fully split scalar CSR row 134637, above 59729. -/
theorem row_134637 : ordinaryPi (FullData.A.row (134637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59729) := ⟨Elkies28.K28R029.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134637 : Fin 149155) 59729
    Elkies28.K28R029.datum155.translatedRoot Elkies28.K28R029.datum156.translatedRoot Elkies28.K28R029.datum157.translatedRoot
    Elkies28.K28R029.datum155.exponent Elkies28.K28R029.datum156.exponent Elkies28.K28R029.datum157.exponent
    Elkies28.K28R029.datum155.root Elkies28.K28R029.datum156.root Elkies28.K28R029.datum157.root
    5972 5973 5974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum155 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum155 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum156 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum156 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum157 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum157 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134637) =
      [(5972, 2), (5973, 2), (5974, 2)])

/-- Fully split scalar CSR row 134638, above 59887. -/
theorem row_134638 : ordinaryPi (FullData.A.row (134638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59887) := ⟨Elkies28.K28R029.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134638 : Fin 149155) 59887
    Elkies28.K28R029.datum167.translatedRoot Elkies28.K28R029.datum168.translatedRoot Elkies28.K28R029.datum169.translatedRoot
    Elkies28.K28R029.datum167.exponent Elkies28.K28R029.datum168.exponent Elkies28.K28R029.datum169.exponent
    Elkies28.K28R029.datum167.root Elkies28.K28R029.datum168.root Elkies28.K28R029.datum169.root
    5984 5985 5986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum167 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum167 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum168 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum168 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum169 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum169 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134638) =
      [(5984, 2), (5985, 2), (5986, 2)])

/-- Fully split scalar CSR row 134639, above 59921. -/
theorem row_134639 : ordinaryPi (FullData.A.row (134639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 59921) := ⟨Elkies28.K28R029.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134639 : Fin 149155) 59921
    Elkies28.K28R029.datum170.translatedRoot Elkies28.K28R029.datum171.translatedRoot Elkies28.K28R029.datum172.translatedRoot
    Elkies28.K28R029.datum170.exponent Elkies28.K28R029.datum171.exponent Elkies28.K28R029.datum172.exponent
    Elkies28.K28R029.datum170.root Elkies28.K28R029.datum171.root Elkies28.K28R029.datum172.root
    5987 5988 5989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum170 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum170 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum171 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum171 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum172 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum172 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134639) =
      [(5987, 2), (5988, 2), (5989, 2)])

/-- Fully split scalar CSR row 134640, above 60029. -/
theorem row_134640 : ordinaryPi (FullData.A.row (134640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60029) := ⟨Elkies28.K28R029.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134640 : Fin 149155) 60029
    Elkies28.K28R029.datum181.translatedRoot Elkies28.K28R029.datum182.translatedRoot Elkies28.K28R029.datum183.translatedRoot
    Elkies28.K28R029.datum181.exponent Elkies28.K28R029.datum182.exponent Elkies28.K28R029.datum183.exponent
    Elkies28.K28R029.datum181.root Elkies28.K28R029.datum182.root Elkies28.K28R029.datum183.root
    5998 5999 6000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum181 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum181 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum182 ∈ Elkies28.K28C029.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum182 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨5999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum183 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum183 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134640) =
      [(5998, 2), (5999, 2), (6000, 2)])

/-- Fully split scalar CSR row 134641, above 60101. -/
theorem row_134641 : ordinaryPi (FullData.A.row (134641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60101) := ⟨Elkies28.K28R029.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134641 : Fin 149155) 60101
    Elkies28.K28R029.datum186.translatedRoot Elkies28.K28R029.datum187.translatedRoot Elkies28.K28R029.datum188.translatedRoot
    Elkies28.K28R029.datum186.exponent Elkies28.K28R029.datum187.exponent Elkies28.K28R029.datum188.exponent
    Elkies28.K28R029.datum186.root Elkies28.K28R029.datum187.root Elkies28.K28R029.datum188.root
    6003 6004 6005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum186 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum186 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum187 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum187 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum188 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum188 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134641) =
      [(6003, 2), (6004, 2), (6005, 2)])

/-- Fully split scalar CSR row 134642, above 60259. -/
theorem row_134642 : ordinaryPi (FullData.A.row (134642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60259) := ⟨Elkies28.K28R029.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134642 : Fin 149155) 60259
    Elkies28.K28R029.datum198.translatedRoot Elkies28.K28R029.datum199.translatedRoot Elkies28.K28R030.datum000.translatedRoot
    Elkies28.K28R029.datum198.exponent Elkies28.K28R029.datum199.exponent Elkies28.K28R030.datum000.exponent
    Elkies28.K28R029.datum198.root Elkies28.K28R029.datum199.root Elkies28.K28R030.datum000.root
    6015 6016 6017
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum198 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum198 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum199 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum199 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum000 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum000 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6017, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134642) =
      [(6015, 2), (6016, 2), (6017, 2)])

/-- Fully split scalar CSR row 134643, above 60509. -/
theorem row_134643 : ordinaryPi (FullData.A.row (134643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60509) := ⟨Elkies28.K28R030.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134643 : Fin 149155) 60509
    Elkies28.K28R030.datum016.translatedRoot Elkies28.K28R030.datum017.translatedRoot Elkies28.K28R030.datum018.translatedRoot
    Elkies28.K28R030.datum016.exponent Elkies28.K28R030.datum017.exponent Elkies28.K28R030.datum018.exponent
    Elkies28.K28R030.datum016.root Elkies28.K28R030.datum017.root Elkies28.K28R030.datum018.root
    6033 6034 6035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum016 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum016 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum017 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum017 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum018 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum018 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134643) =
      [(6033, 2), (6034, 2), (6035, 2)])

/-- Fully split scalar CSR row 134644, above 60589. -/
theorem row_134644 : ordinaryPi (FullData.A.row (134644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60589) := ⟨Elkies28.K28R030.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134644 : Fin 149155) 60589
    Elkies28.K28R030.datum022.translatedRoot Elkies28.K28R030.datum023.translatedRoot Elkies28.K28R030.datum024.translatedRoot
    Elkies28.K28R030.datum022.exponent Elkies28.K28R030.datum023.exponent Elkies28.K28R030.datum024.exponent
    Elkies28.K28R030.datum022.root Elkies28.K28R030.datum023.root Elkies28.K28R030.datum024.root
    6039 6040 6041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum022 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum022 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum023 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum023 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum024 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum024 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134644) =
      [(6039, 2), (6040, 2), (6041, 2)])

/-- Fully split scalar CSR row 134645, above 60623. -/
theorem row_134645 : ordinaryPi (FullData.A.row (134645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 60623) := ⟨Elkies28.K28R030.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134645 : Fin 149155) 60623
    Elkies28.K28R030.datum026.translatedRoot Elkies28.K28R030.datum027.translatedRoot Elkies28.K28R030.datum028.translatedRoot
    Elkies28.K28R030.datum026.exponent Elkies28.K28R030.datum027.exponent Elkies28.K28R030.datum028.exponent
    Elkies28.K28R030.datum026.root Elkies28.K28R030.datum027.root Elkies28.K28R030.datum028.root
    6043 6044 6045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum026 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum026 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum027 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum027 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum028 ∈ Elkies28.K28C030.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum028 ∈ Elkies28.K28T00N003.rawData := by
        rw [Elkies28.K28T00N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R030.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134645) =
      [(6043, 2), (6044, 2), (6045, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
