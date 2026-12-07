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
/-- Fully split scalar CSR row 141846, above 600881. -/
theorem row_141846 : ordinaryPi (FullData.A.row (141846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600881) := ⟨Elkies28.K28Z001.datum677.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141846 : Fin 149155) 600881
    Elkies28.K28Z001.datum677.translatedRoot Elkies28.K28Z001.datum678.translatedRoot Elkies28.K28Z001.datum679.translatedRoot
    Elkies28.K28Z001.datum677.exponent Elkies28.K28Z001.datum678.exponent Elkies28.K28Z001.datum679.exponent
    Elkies28.K28Z001.datum677.root Elkies28.K28Z001.datum678.root Elkies28.K28Z001.datum679.root
    49094 49095 49096
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum677 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum677 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum677 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum678 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum678 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum678 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum679 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum679 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum679 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49096, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141846) =
      [(49094, 2), (49095, 2), (49096, 2)])

/-- Fully split scalar CSR row 141847, above 600959. -/
theorem row_141847 : ordinaryPi (FullData.A.row (141847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600959) := ⟨Elkies28.K28Z001.datum683.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141847 : Fin 149155) 600959
    Elkies28.K28Z001.datum683.translatedRoot Elkies28.K28Z001.datum684.translatedRoot Elkies28.K28Z001.datum685.translatedRoot
    Elkies28.K28Z001.datum683.exponent Elkies28.K28Z001.datum684.exponent Elkies28.K28Z001.datum685.exponent
    Elkies28.K28Z001.datum683.root Elkies28.K28Z001.datum684.root Elkies28.K28Z001.datum685.root
    49100 49101 49102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum683 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum683 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum683 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum684 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum684 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum684 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum685 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum685 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum685 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141847) =
      [(49100, 2), (49101, 2), (49102, 2)])

/-- Fully split scalar CSR row 141848, above 600973. -/
theorem row_141848 : ordinaryPi (FullData.A.row (141848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 600973) := ⟨Elkies28.K28Z001.datum687.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141848 : Fin 149155) 600973
    Elkies28.K28Z001.datum687.translatedRoot Elkies28.K28Z001.datum688.translatedRoot Elkies28.K28Z001.datum689.translatedRoot
    Elkies28.K28Z001.datum687.exponent Elkies28.K28Z001.datum688.exponent Elkies28.K28Z001.datum689.exponent
    Elkies28.K28Z001.datum687.root Elkies28.K28Z001.datum688.root Elkies28.K28Z001.datum689.root
    49104 49105 49106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum687 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum687 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum687 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum688 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum688 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum688 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum689 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum689 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum689 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141848) =
      [(49104, 2), (49105, 2), (49106, 2)])

/-- Fully split scalar CSR row 141849, above 601219. -/
theorem row_141849 : ordinaryPi (FullData.A.row (141849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 601219) := ⟨Elkies28.K28Z001.datum700.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141849 : Fin 149155) 601219
    Elkies28.K28Z001.datum700.translatedRoot Elkies28.K28Z001.datum701.translatedRoot Elkies28.K28Z001.datum702.translatedRoot
    Elkies28.K28Z001.datum700.exponent Elkies28.K28Z001.datum701.exponent Elkies28.K28Z001.datum702.exponent
    Elkies28.K28Z001.datum700.root Elkies28.K28Z001.datum701.root Elkies28.K28Z001.datum702.root
    49117 49118 49119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum700 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum700 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum700 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum701 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum701 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum701 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum702 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum702 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum702 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141849) =
      [(49117, 2), (49118, 2), (49119, 2)])

/-- Fully split scalar CSR row 141850, above 601357. -/
theorem row_141850 : ordinaryPi (FullData.A.row (141850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 601357) := ⟨Elkies28.K28Z001.datum709.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141850 : Fin 149155) 601357
    Elkies28.K28Z001.datum709.translatedRoot Elkies28.K28Z001.datum710.translatedRoot Elkies28.K28Z001.datum711.translatedRoot
    Elkies28.K28Z001.datum709.exponent Elkies28.K28Z001.datum710.exponent Elkies28.K28Z001.datum711.exponent
    Elkies28.K28Z001.datum709.root Elkies28.K28Z001.datum710.root Elkies28.K28Z001.datum711.root
    49126 49127 49128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum709 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum709 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum709 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum710 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum710 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum710 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum711 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum711 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum711 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141850) =
      [(49126, 2), (49127, 2), (49128, 2)])

/-- Fully split scalar CSR row 141851, above 601451. -/
theorem row_141851 : ordinaryPi (FullData.A.row (141851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 601451) := ⟨Elkies28.K28Z001.datum714.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141851 : Fin 149155) 601451
    Elkies28.K28Z001.datum714.translatedRoot Elkies28.K28Z001.datum715.translatedRoot Elkies28.K28Z001.datum716.translatedRoot
    Elkies28.K28Z001.datum714.exponent Elkies28.K28Z001.datum715.exponent Elkies28.K28Z001.datum716.exponent
    Elkies28.K28Z001.datum714.root Elkies28.K28Z001.datum715.root Elkies28.K28Z001.datum716.root
    49131 49132 49133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum714 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum714 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum714 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum715 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum715 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum715 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum716 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum716 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum716 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141851) =
      [(49131, 2), (49132, 2), (49133, 2)])

/-- Fully split scalar CSR row 141852, above 601669. -/
theorem row_141852 : ordinaryPi (FullData.A.row (141852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 601669) := ⟨Elkies28.K28Z001.datum722.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141852 : Fin 149155) 601669
    Elkies28.K28Z001.datum722.translatedRoot Elkies28.K28Z001.datum723.translatedRoot Elkies28.K28Z001.datum724.translatedRoot
    Elkies28.K28Z001.datum722.exponent Elkies28.K28Z001.datum723.exponent Elkies28.K28Z001.datum724.exponent
    Elkies28.K28Z001.datum722.root Elkies28.K28Z001.datum723.root Elkies28.K28Z001.datum724.root
    49139 49140 49141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum722 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum722 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum722 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum723 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum723 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum723 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum724 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum724 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum724 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141852) =
      [(49139, 2), (49140, 2), (49141, 2)])

/-- Fully split scalar CSR row 141853, above 601771. -/
theorem row_141853 : ordinaryPi (FullData.A.row (141853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 601771) := ⟨Elkies28.K28Z001.datum731.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141853 : Fin 149155) 601771
    Elkies28.K28Z001.datum731.translatedRoot Elkies28.K28Z001.datum732.translatedRoot Elkies28.K28Z001.datum733.translatedRoot
    Elkies28.K28Z001.datum731.exponent Elkies28.K28Z001.datum732.exponent Elkies28.K28Z001.datum733.exponent
    Elkies28.K28Z001.datum731.root Elkies28.K28Z001.datum732.root Elkies28.K28Z001.datum733.root
    49148 49149 49150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum731 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum731 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum731 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum732 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum732 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum732 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum733 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum733 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum733 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141853) =
      [(49148, 2), (49149, 2), (49150, 2)])

/-- Fully split scalar CSR row 141854, above 601883. -/
theorem row_141854 : ordinaryPi (FullData.A.row (141854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 601883) := ⟨Elkies28.K28Z001.datum736.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141854 : Fin 149155) 601883
    Elkies28.K28Z001.datum736.translatedRoot Elkies28.K28Z001.datum737.translatedRoot Elkies28.K28Z001.datum738.translatedRoot
    Elkies28.K28Z001.datum736.exponent Elkies28.K28Z001.datum737.exponent Elkies28.K28Z001.datum738.exponent
    Elkies28.K28Z001.datum736.root Elkies28.K28Z001.datum737.root Elkies28.K28Z001.datum738.root
    49153 49154 49155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum736 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum736 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum736 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum737 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum737 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum737 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum738 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum738 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum738 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141854) =
      [(49153, 2), (49154, 2), (49155, 2)])

/-- Fully split scalar CSR row 141855, above 602033. -/
theorem row_141855 : ordinaryPi (FullData.A.row (141855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602033) := ⟨Elkies28.K28Z001.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141855 : Fin 149155) 602033
    Elkies28.K28Z001.datum746.translatedRoot Elkies28.K28Z001.datum747.translatedRoot Elkies28.K28Z001.datum748.translatedRoot
    Elkies28.K28Z001.datum746.exponent Elkies28.K28Z001.datum747.exponent Elkies28.K28Z001.datum748.exponent
    Elkies28.K28Z001.datum746.root Elkies28.K28Z001.datum747.root Elkies28.K28Z001.datum748.root
    49163 49164 49165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum746 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum746 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum746 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum747 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum747 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum747 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum748 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum748 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum748 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141855) =
      [(49163, 2), (49164, 2), (49165, 2)])

/-- Fully split scalar CSR row 141856, above 602039. -/
theorem row_141856 : ordinaryPi (FullData.A.row (141856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602039) := ⟨Elkies28.K28Z001.datum749.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141856 : Fin 149155) 602039
    Elkies28.K28Z001.datum749.translatedRoot Elkies28.K28Z001.datum750.translatedRoot Elkies28.K28Z001.datum751.translatedRoot
    Elkies28.K28Z001.datum749.exponent Elkies28.K28Z001.datum750.exponent Elkies28.K28Z001.datum751.exponent
    Elkies28.K28Z001.datum749.root Elkies28.K28Z001.datum750.root Elkies28.K28Z001.datum751.root
    49166 49167 49168
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum749 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum749 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum749 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum750 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum750 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum750 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum751 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum751 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum751 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49168, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141856) =
      [(49166, 2), (49167, 2), (49168, 2)])

/-- Fully split scalar CSR row 141857, above 602093. -/
theorem row_141857 : ordinaryPi (FullData.A.row (141857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602093) := ⟨Elkies28.K28Z001.datum755.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141857 : Fin 149155) 602093
    Elkies28.K28Z001.datum755.translatedRoot Elkies28.K28Z001.datum756.translatedRoot Elkies28.K28Z001.datum757.translatedRoot
    Elkies28.K28Z001.datum755.exponent Elkies28.K28Z001.datum756.exponent Elkies28.K28Z001.datum757.exponent
    Elkies28.K28Z001.datum755.root Elkies28.K28Z001.datum756.root Elkies28.K28Z001.datum757.root
    49172 49173 49174
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum755 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum755 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum755 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum756 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum756 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum756 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum757 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum757 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum757 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49174, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141857) =
      [(49172, 2), (49173, 2), (49174, 2)])

/-- Fully split scalar CSR row 141858, above 602137. -/
theorem row_141858 : ordinaryPi (FullData.A.row (141858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602137) := ⟨Elkies28.K28Z001.datum760.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141858 : Fin 149155) 602137
    Elkies28.K28Z001.datum760.translatedRoot Elkies28.K28Z001.datum761.translatedRoot Elkies28.K28Z001.datum762.translatedRoot
    Elkies28.K28Z001.datum760.exponent Elkies28.K28Z001.datum761.exponent Elkies28.K28Z001.datum762.exponent
    Elkies28.K28Z001.datum760.root Elkies28.K28Z001.datum761.root Elkies28.K28Z001.datum762.root
    49177 49178 49179
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum760 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum760 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum760 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum761 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum761 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum761 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum762 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum762 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum762 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49179, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141858) =
      [(49177, 2), (49178, 2), (49179, 2)])

/-- Fully split scalar CSR row 141859, above 602141. -/
theorem row_141859 : ordinaryPi (FullData.A.row (141859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602141) := ⟨Elkies28.K28Z001.datum763.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141859 : Fin 149155) 602141
    Elkies28.K28Z001.datum763.translatedRoot Elkies28.K28Z001.datum764.translatedRoot Elkies28.K28Z001.datum765.translatedRoot
    Elkies28.K28Z001.datum763.exponent Elkies28.K28Z001.datum764.exponent Elkies28.K28Z001.datum765.exponent
    Elkies28.K28Z001.datum763.root Elkies28.K28Z001.datum764.root Elkies28.K28Z001.datum765.root
    49180 49181 49182
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum763 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum763 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum763 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum764 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum764 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum764 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum765 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum765 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum765 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49182, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141859) =
      [(49180, 2), (49181, 2), (49182, 2)])

/-- Fully split scalar CSR row 141860, above 602197. -/
theorem row_141860 : ordinaryPi (FullData.A.row (141860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602197) := ⟨Elkies28.K28Z001.datum766.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141860 : Fin 149155) 602197
    Elkies28.K28Z001.datum766.translatedRoot Elkies28.K28Z001.datum767.translatedRoot Elkies28.K28Z001.datum768.translatedRoot
    Elkies28.K28Z001.datum766.exponent Elkies28.K28Z001.datum767.exponent Elkies28.K28Z001.datum768.exponent
    Elkies28.K28Z001.datum766.root Elkies28.K28Z001.datum767.root Elkies28.K28Z001.datum768.root
    49183 49184 49185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum766 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum766 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum766 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum767 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum767 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum767 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum768 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum768 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum768 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141860) =
      [(49183, 2), (49184, 2), (49185, 2)])

/-- Fully split scalar CSR row 141861, above 602221. -/
theorem row_141861 : ordinaryPi (FullData.A.row (141861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602221) := ⟨Elkies28.K28Z001.datum769.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141861 : Fin 149155) 602221
    Elkies28.K28Z001.datum769.translatedRoot Elkies28.K28Z001.datum770.translatedRoot Elkies28.K28Z001.datum771.translatedRoot
    Elkies28.K28Z001.datum769.exponent Elkies28.K28Z001.datum770.exponent Elkies28.K28Z001.datum771.exponent
    Elkies28.K28Z001.datum769.root Elkies28.K28Z001.datum770.root Elkies28.K28Z001.datum771.root
    49186 49187 49188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum769 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum769 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum769 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum770 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum770 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum770 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum771 ∈ Elkies28.K28C245.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum771 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum771 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141861) =
      [(49186, 2), (49187, 2), (49188, 2)])

/-- Fully split scalar CSR row 141862, above 602521. -/
theorem row_141862 : ordinaryPi (FullData.A.row (141862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602521) := ⟨Elkies28.K28Z001.datum790.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141862 : Fin 149155) 602521
    Elkies28.K28Z001.datum790.translatedRoot Elkies28.K28Z001.datum791.translatedRoot Elkies28.K28Z001.datum792.translatedRoot
    Elkies28.K28Z001.datum790.exponent Elkies28.K28Z001.datum791.exponent Elkies28.K28Z001.datum792.exponent
    Elkies28.K28Z001.datum790.root Elkies28.K28Z001.datum791.root Elkies28.K28Z001.datum792.root
    49207 49208 49209
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum790 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum790 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum790 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum791 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum791 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum791 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum792 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum792 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum792 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49209, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141862) =
      [(49207, 2), (49208, 2), (49209, 2)])

/-- Fully split scalar CSR row 141863, above 602543. -/
theorem row_141863 : ordinaryPi (FullData.A.row (141863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602543) := ⟨Elkies28.K28Z001.datum793.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141863 : Fin 149155) 602543
    Elkies28.K28Z001.datum793.translatedRoot Elkies28.K28Z001.datum794.translatedRoot Elkies28.K28Z001.datum795.translatedRoot
    Elkies28.K28Z001.datum793.exponent Elkies28.K28Z001.datum794.exponent Elkies28.K28Z001.datum795.exponent
    Elkies28.K28Z001.datum793.root Elkies28.K28Z001.datum794.root Elkies28.K28Z001.datum795.root
    49210 49211 49212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum793 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum793 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum793 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum794 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum794 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum794 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum795 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum795 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum795 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141863) =
      [(49210, 2), (49211, 2), (49212, 2)])

/-- Fully split scalar CSR row 141864, above 602551. -/
theorem row_141864 : ordinaryPi (FullData.A.row (141864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602551) := ⟨Elkies28.K28Z001.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141864 : Fin 149155) 602551
    Elkies28.K28Z001.datum796.translatedRoot Elkies28.K28Z001.datum797.translatedRoot Elkies28.K28Z001.datum798.translatedRoot
    Elkies28.K28Z001.datum796.exponent Elkies28.K28Z001.datum797.exponent Elkies28.K28Z001.datum798.exponent
    Elkies28.K28Z001.datum796.root Elkies28.K28Z001.datum797.root Elkies28.K28Z001.datum798.root
    49213 49214 49215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum796 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum796 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum796 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum797 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum797 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum797 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum798 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum798 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum798 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141864) =
      [(49213, 2), (49214, 2), (49215, 2)])

/-- Fully split scalar CSR row 141865, above 602639. -/
theorem row_141865 : ordinaryPi (FullData.A.row (141865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602639) := ⟨Elkies28.K28Z001.datum801.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141865 : Fin 149155) 602639
    Elkies28.K28Z001.datum801.translatedRoot Elkies28.K28Z001.datum802.translatedRoot Elkies28.K28Z001.datum803.translatedRoot
    Elkies28.K28Z001.datum801.exponent Elkies28.K28Z001.datum802.exponent Elkies28.K28Z001.datum803.exponent
    Elkies28.K28Z001.datum801.root Elkies28.K28Z001.datum802.root Elkies28.K28Z001.datum803.root
    49218 49219 49220
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum801 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum801 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum801 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum802 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum802 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum802 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum803 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum803 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum803 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49220, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141865) =
      [(49218, 2), (49219, 2), (49220, 2)])

/-- Fully split scalar CSR row 141866, above 602677. -/
theorem row_141866 : ordinaryPi (FullData.A.row (141866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602677) := ⟨Elkies28.K28Z001.datum804.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141866 : Fin 149155) 602677
    Elkies28.K28Z001.datum804.translatedRoot Elkies28.K28Z001.datum805.translatedRoot Elkies28.K28Z001.datum806.translatedRoot
    Elkies28.K28Z001.datum804.exponent Elkies28.K28Z001.datum805.exponent Elkies28.K28Z001.datum806.exponent
    Elkies28.K28Z001.datum804.root Elkies28.K28Z001.datum805.root Elkies28.K28Z001.datum806.root
    49221 49222 49223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum804 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum804 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum804 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum805 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum805 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum805 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum806 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum806 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum806 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141866) =
      [(49221, 2), (49222, 2), (49223, 2)])

/-- Fully split scalar CSR row 141867, above 602743. -/
theorem row_141867 : ordinaryPi (FullData.A.row (141867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 602743) := ⟨Elkies28.K28Z001.datum813.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141867 : Fin 149155) 602743
    Elkies28.K28Z001.datum813.translatedRoot Elkies28.K28Z001.datum814.translatedRoot Elkies28.K28Z001.datum815.translatedRoot
    Elkies28.K28Z001.datum813.exponent Elkies28.K28Z001.datum814.exponent Elkies28.K28Z001.datum815.exponent
    Elkies28.K28Z001.datum813.root Elkies28.K28Z001.datum814.root Elkies28.K28Z001.datum815.root
    49230 49231 49232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum813 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum813 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum813 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum814 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum814 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum814 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum815 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum815 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum815 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141867) =
      [(49230, 2), (49231, 2), (49232, 2)])

/-- Fully split scalar CSR row 141868, above 603077. -/
theorem row_141868 : ordinaryPi (FullData.A.row (141868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603077) := ⟨Elkies28.K28Z001.datum831.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141868 : Fin 149155) 603077
    Elkies28.K28Z001.datum831.translatedRoot Elkies28.K28Z001.datum832.translatedRoot Elkies28.K28Z001.datum833.translatedRoot
    Elkies28.K28Z001.datum831.exponent Elkies28.K28Z001.datum832.exponent Elkies28.K28Z001.datum833.exponent
    Elkies28.K28Z001.datum831.root Elkies28.K28Z001.datum832.root Elkies28.K28Z001.datum833.root
    49248 49249 49250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum831 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum831 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum831 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum832 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum832 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum832 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum833 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum833 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum833 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141868) =
      [(49248, 2), (49249, 2), (49250, 2)])

/-- Fully split scalar CSR row 141869, above 603101. -/
theorem row_141869 : ordinaryPi (FullData.A.row (141869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603101) := ⟨Elkies28.K28Z001.datum834.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141869 : Fin 149155) 603101
    Elkies28.K28Z001.datum834.translatedRoot Elkies28.K28Z001.datum835.translatedRoot Elkies28.K28Z001.datum836.translatedRoot
    Elkies28.K28Z001.datum834.exponent Elkies28.K28Z001.datum835.exponent Elkies28.K28Z001.datum836.exponent
    Elkies28.K28Z001.datum834.root Elkies28.K28Z001.datum835.root Elkies28.K28Z001.datum836.root
    49251 49252 49253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum834 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum834 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum834 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum835 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum835 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum835 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum836 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum836 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum836 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141869) =
      [(49251, 2), (49252, 2), (49253, 2)])

/-- Fully split scalar CSR row 141870, above 603209. -/
theorem row_141870 : ordinaryPi (FullData.A.row (141870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603209) := ⟨Elkies28.K28Z001.datum843.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141870 : Fin 149155) 603209
    Elkies28.K28Z001.datum843.translatedRoot Elkies28.K28Z001.datum844.translatedRoot Elkies28.K28Z001.datum845.translatedRoot
    Elkies28.K28Z001.datum843.exponent Elkies28.K28Z001.datum844.exponent Elkies28.K28Z001.datum845.exponent
    Elkies28.K28Z001.datum843.root Elkies28.K28Z001.datum844.root Elkies28.K28Z001.datum845.root
    49260 49261 49262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum843 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum843 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum843 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum844 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum844 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum844 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum845 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum845 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum845 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141870) =
      [(49260, 2), (49261, 2), (49262, 2)])

/-- Fully split scalar CSR row 141871, above 603227. -/
theorem row_141871 : ordinaryPi (FullData.A.row (141871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603227) := ⟨Elkies28.K28Z001.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141871 : Fin 149155) 603227
    Elkies28.K28Z001.datum847.translatedRoot Elkies28.K28Z001.datum848.translatedRoot Elkies28.K28Z001.datum849.translatedRoot
    Elkies28.K28Z001.datum847.exponent Elkies28.K28Z001.datum848.exponent Elkies28.K28Z001.datum849.exponent
    Elkies28.K28Z001.datum847.root Elkies28.K28Z001.datum848.root Elkies28.K28Z001.datum849.root
    49264 49265 49266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum847 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum847 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum847 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum848 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum848 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum848 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum849 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum849 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum849 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141871) =
      [(49264, 2), (49265, 2), (49266, 2)])

/-- Fully split scalar CSR row 141872, above 603389. -/
theorem row_141872 : ordinaryPi (FullData.A.row (141872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603389) := ⟨Elkies28.K28Z001.datum854.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141872 : Fin 149155) 603389
    Elkies28.K28Z001.datum854.translatedRoot Elkies28.K28Z001.datum855.translatedRoot Elkies28.K28Z001.datum856.translatedRoot
    Elkies28.K28Z001.datum854.exponent Elkies28.K28Z001.datum855.exponent Elkies28.K28Z001.datum856.exponent
    Elkies28.K28Z001.datum854.root Elkies28.K28Z001.datum855.root Elkies28.K28Z001.datum856.root
    49271 49272 49273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum854 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum854 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum854 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum855 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum855 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum855 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum856 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum856 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum856 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141872) =
      [(49271, 2), (49272, 2), (49273, 2)])

/-- Fully split scalar CSR row 141873, above 603401. -/
theorem row_141873 : ordinaryPi (FullData.A.row (141873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603401) := ⟨Elkies28.K28Z001.datum857.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141873 : Fin 149155) 603401
    Elkies28.K28Z001.datum857.translatedRoot Elkies28.K28Z001.datum858.translatedRoot Elkies28.K28Z001.datum859.translatedRoot
    Elkies28.K28Z001.datum857.exponent Elkies28.K28Z001.datum858.exponent Elkies28.K28Z001.datum859.exponent
    Elkies28.K28Z001.datum857.root Elkies28.K28Z001.datum858.root Elkies28.K28Z001.datum859.root
    49274 49275 49276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum857 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum857 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum857 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum858 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum858 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum858 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum859 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum859 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum859 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141873) =
      [(49274, 2), (49275, 2), (49276, 2)])

/-- Fully split scalar CSR row 141874, above 603503. -/
theorem row_141874 : ordinaryPi (FullData.A.row (141874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603503) := ⟨Elkies28.K28Z001.datum863.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141874 : Fin 149155) 603503
    Elkies28.K28Z001.datum863.translatedRoot Elkies28.K28Z001.datum864.translatedRoot Elkies28.K28Z001.datum865.translatedRoot
    Elkies28.K28Z001.datum863.exponent Elkies28.K28Z001.datum864.exponent Elkies28.K28Z001.datum865.exponent
    Elkies28.K28Z001.datum863.root Elkies28.K28Z001.datum864.root Elkies28.K28Z001.datum865.root
    49280 49281 49282
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum863 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum863 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum863 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum864 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum864 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum864 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum865 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum865 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum865 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49282, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141874) =
      [(49280, 2), (49281, 2), (49282, 2)])

/-- Fully split scalar CSR row 141875, above 603521. -/
theorem row_141875 : ordinaryPi (FullData.A.row (141875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603521) := ⟨Elkies28.K28Z001.datum866.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141875 : Fin 149155) 603521
    Elkies28.K28Z001.datum866.translatedRoot Elkies28.K28Z001.datum867.translatedRoot Elkies28.K28Z001.datum868.translatedRoot
    Elkies28.K28Z001.datum866.exponent Elkies28.K28Z001.datum867.exponent Elkies28.K28Z001.datum868.exponent
    Elkies28.K28Z001.datum866.root Elkies28.K28Z001.datum867.root Elkies28.K28Z001.datum868.root
    49283 49284 49285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum866 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum866 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum866 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum867 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum867 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum867 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum868 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum868 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum868 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141875) =
      [(49283, 2), (49284, 2), (49285, 2)])

/-- Fully split scalar CSR row 141876, above 603529. -/
theorem row_141876 : ordinaryPi (FullData.A.row (141876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603529) := ⟨Elkies28.K28Z001.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141876 : Fin 149155) 603529
    Elkies28.K28Z001.datum870.translatedRoot Elkies28.K28Z001.datum871.translatedRoot Elkies28.K28Z001.datum872.translatedRoot
    Elkies28.K28Z001.datum870.exponent Elkies28.K28Z001.datum871.exponent Elkies28.K28Z001.datum872.exponent
    Elkies28.K28Z001.datum870.root Elkies28.K28Z001.datum871.root Elkies28.K28Z001.datum872.root
    49287 49288 49289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum870 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum870 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum870 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum871 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum871 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum871 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum872 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum872 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum872 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141876) =
      [(49287, 2), (49288, 2), (49289, 2)])

/-- Fully split scalar CSR row 141877, above 603557. -/
theorem row_141877 : ordinaryPi (FullData.A.row (141877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603557) := ⟨Elkies28.K28Z001.datum875.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141877 : Fin 149155) 603557
    Elkies28.K28Z001.datum875.translatedRoot Elkies28.K28Z001.datum876.translatedRoot Elkies28.K28Z001.datum877.translatedRoot
    Elkies28.K28Z001.datum875.exponent Elkies28.K28Z001.datum876.exponent Elkies28.K28Z001.datum877.exponent
    Elkies28.K28Z001.datum875.root Elkies28.K28Z001.datum876.root Elkies28.K28Z001.datum877.root
    49292 49293 49294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum875 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum875 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum875 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum876 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum876 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum876 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum877 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum877 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum877 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141877) =
      [(49292, 2), (49293, 2), (49294, 2)])

/-- Fully split scalar CSR row 141878, above 603623. -/
theorem row_141878 : ordinaryPi (FullData.A.row (141878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603623) := ⟨Elkies28.K28Z001.datum879.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141878 : Fin 149155) 603623
    Elkies28.K28Z001.datum879.translatedRoot Elkies28.K28Z001.datum880.translatedRoot Elkies28.K28Z001.datum881.translatedRoot
    Elkies28.K28Z001.datum879.exponent Elkies28.K28Z001.datum880.exponent Elkies28.K28Z001.datum881.exponent
    Elkies28.K28Z001.datum879.root Elkies28.K28Z001.datum880.root Elkies28.K28Z001.datum881.root
    49296 49297 49298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum879 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum879 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum879 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum880 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum880 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum880 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum881 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum881 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum881 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141878) =
      [(49296, 2), (49297, 2), (49298, 2)])

/-- Fully split scalar CSR row 141879, above 603739. -/
theorem row_141879 : ordinaryPi (FullData.A.row (141879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603739) := ⟨Elkies28.K28Z001.datum885.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141879 : Fin 149155) 603739
    Elkies28.K28Z001.datum885.translatedRoot Elkies28.K28Z001.datum886.translatedRoot Elkies28.K28Z001.datum887.translatedRoot
    Elkies28.K28Z001.datum885.exponent Elkies28.K28Z001.datum886.exponent Elkies28.K28Z001.datum887.exponent
    Elkies28.K28Z001.datum885.root Elkies28.K28Z001.datum886.root Elkies28.K28Z001.datum887.root
    49302 49303 49304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum885 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum885 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum885 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum886 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum886 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum886 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum887 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum887 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum887 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141879) =
      [(49302, 2), (49303, 2), (49304, 2)])

/-- Fully split scalar CSR row 141880, above 603761. -/
theorem row_141880 : ordinaryPi (FullData.A.row (141880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603761) := ⟨Elkies28.K28Z001.datum888.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141880 : Fin 149155) 603761
    Elkies28.K28Z001.datum888.translatedRoot Elkies28.K28Z001.datum889.translatedRoot Elkies28.K28Z001.datum890.translatedRoot
    Elkies28.K28Z001.datum888.exponent Elkies28.K28Z001.datum889.exponent Elkies28.K28Z001.datum890.exponent
    Elkies28.K28Z001.datum888.root Elkies28.K28Z001.datum889.root Elkies28.K28Z001.datum890.root
    49305 49306 49307
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum888 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum888 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum888 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum889 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum889 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum889 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum890 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum890 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum890 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49307, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141880) =
      [(49305, 2), (49306, 2), (49307, 2)])

/-- Fully split scalar CSR row 141881, above 603847. -/
theorem row_141881 : ordinaryPi (FullData.A.row (141881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603847) := ⟨Elkies28.K28Z001.datum896.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141881 : Fin 149155) 603847
    Elkies28.K28Z001.datum896.translatedRoot Elkies28.K28Z001.datum897.translatedRoot Elkies28.K28Z001.datum898.translatedRoot
    Elkies28.K28Z001.datum896.exponent Elkies28.K28Z001.datum897.exponent Elkies28.K28Z001.datum898.exponent
    Elkies28.K28Z001.datum896.root Elkies28.K28Z001.datum897.root Elkies28.K28Z001.datum898.root
    49313 49314 49315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum896 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum896 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum896 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum897 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum897 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum897 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum898 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum898 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum898 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141881) =
      [(49313, 2), (49314, 2), (49315, 2)])

/-- Fully split scalar CSR row 141882, above 603893. -/
theorem row_141882 : ordinaryPi (FullData.A.row (141882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603893) := ⟨Elkies28.K28Z001.datum899.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141882 : Fin 149155) 603893
    Elkies28.K28Z001.datum899.translatedRoot Elkies28.K28Z001.datum900.translatedRoot Elkies28.K28Z001.datum901.translatedRoot
    Elkies28.K28Z001.datum899.exponent Elkies28.K28Z001.datum900.exponent Elkies28.K28Z001.datum901.exponent
    Elkies28.K28Z001.datum899.root Elkies28.K28Z001.datum900.root Elkies28.K28Z001.datum901.root
    49316 49317 49318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum899 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum899 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum899 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum900 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum900 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum900 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum901 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum901 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum901 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141882) =
      [(49316, 2), (49317, 2), (49318, 2)])

/-- Fully split scalar CSR row 141883, above 603919. -/
theorem row_141883 : ordinaryPi (FullData.A.row (141883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603919) := ⟨Elkies28.K28Z001.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141883 : Fin 149155) 603919
    Elkies28.K28Z001.datum904.translatedRoot Elkies28.K28Z001.datum905.translatedRoot Elkies28.K28Z001.datum906.translatedRoot
    Elkies28.K28Z001.datum904.exponent Elkies28.K28Z001.datum905.exponent Elkies28.K28Z001.datum906.exponent
    Elkies28.K28Z001.datum904.root Elkies28.K28Z001.datum905.root Elkies28.K28Z001.datum906.root
    49321 49322 49323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum904 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum904 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum904 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum905 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum905 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum905 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum906 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum906 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum906 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141883) =
      [(49321, 2), (49322, 2), (49323, 2)])

/-- Fully split scalar CSR row 141884, above 603989. -/
theorem row_141884 : ordinaryPi (FullData.A.row (141884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 603989) := ⟨Elkies28.K28Z001.datum910.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141884 : Fin 149155) 603989
    Elkies28.K28Z001.datum910.translatedRoot Elkies28.K28Z001.datum911.translatedRoot Elkies28.K28Z001.datum912.translatedRoot
    Elkies28.K28Z001.datum910.exponent Elkies28.K28Z001.datum911.exponent Elkies28.K28Z001.datum912.exponent
    Elkies28.K28Z001.datum910.root Elkies28.K28Z001.datum911.root Elkies28.K28Z001.datum912.root
    49327 49328 49329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum910 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum910 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum910 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum911 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum911 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum911 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum912 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum912 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum912 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141884) =
      [(49327, 2), (49328, 2), (49329, 2)])

/-- Fully split scalar CSR row 141885, above 604007. -/
theorem row_141885 : ordinaryPi (FullData.A.row (141885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 604007) := ⟨Elkies28.K28Z001.datum913.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141885 : Fin 149155) 604007
    Elkies28.K28Z001.datum913.translatedRoot Elkies28.K28Z001.datum914.translatedRoot Elkies28.K28Z001.datum915.translatedRoot
    Elkies28.K28Z001.datum913.exponent Elkies28.K28Z001.datum914.exponent Elkies28.K28Z001.datum915.exponent
    Elkies28.K28Z001.datum913.root Elkies28.K28Z001.datum914.root Elkies28.K28Z001.datum915.root
    49330 49331 49332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum913 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum913 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum913 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum914 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum914 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum914 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum915 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum915 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum915 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141885) =
      [(49330, 2), (49331, 2), (49332, 2)])

/-- Fully split scalar CSR row 141886, above 604433. -/
theorem row_141886 : ordinaryPi (FullData.A.row (141886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 604433) := ⟨Elkies28.K28Z001.datum933.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141886 : Fin 149155) 604433
    Elkies28.K28Z001.datum933.translatedRoot Elkies28.K28Z001.datum934.translatedRoot Elkies28.K28Z001.datum935.translatedRoot
    Elkies28.K28Z001.datum933.exponent Elkies28.K28Z001.datum934.exponent Elkies28.K28Z001.datum935.exponent
    Elkies28.K28Z001.datum933.root Elkies28.K28Z001.datum934.root Elkies28.K28Z001.datum935.root
    49350 49351 49352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum933 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum933 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum933 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum934 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum934 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum934 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum935 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum935 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum935 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141886) =
      [(49350, 2), (49351, 2), (49352, 2)])

/-- Fully split scalar CSR row 141887, above 604589. -/
theorem row_141887 : ordinaryPi (FullData.A.row (141887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 604589) := ⟨Elkies28.K28Z001.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141887 : Fin 149155) 604589
    Elkies28.K28Z001.datum941.translatedRoot Elkies28.K28Z001.datum942.translatedRoot Elkies28.K28Z001.datum943.translatedRoot
    Elkies28.K28Z001.datum941.exponent Elkies28.K28Z001.datum942.exponent Elkies28.K28Z001.datum943.exponent
    Elkies28.K28Z001.datum941.root Elkies28.K28Z001.datum942.root Elkies28.K28Z001.datum943.root
    49358 49359 49360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum941 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum941 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum941 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum942 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum942 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum942 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum943 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum943 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum943 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141887) =
      [(49358, 2), (49359, 2), (49360, 2)])

/-- Fully split scalar CSR row 141888, above 604753. -/
theorem row_141888 : ordinaryPi (FullData.A.row (141888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 604753) := ⟨Elkies28.K28Z001.datum953.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141888 : Fin 149155) 604753
    Elkies28.K28Z001.datum953.translatedRoot Elkies28.K28Z001.datum954.translatedRoot Elkies28.K28Z001.datum955.translatedRoot
    Elkies28.K28Z001.datum953.exponent Elkies28.K28Z001.datum954.exponent Elkies28.K28Z001.datum955.exponent
    Elkies28.K28Z001.datum953.root Elkies28.K28Z001.datum954.root Elkies28.K28Z001.datum955.root
    49370 49371 49372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum953 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum953 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum953 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum954 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum954 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum954 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum955 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum955 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum955 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141888) =
      [(49370, 2), (49371, 2), (49372, 2)])

/-- Fully split scalar CSR row 141889, above 604823. -/
theorem row_141889 : ordinaryPi (FullData.A.row (141889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 604823) := ⟨Elkies28.K28Z001.datum960.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141889 : Fin 149155) 604823
    Elkies28.K28Z001.datum960.translatedRoot Elkies28.K28Z001.datum961.translatedRoot Elkies28.K28Z001.datum962.translatedRoot
    Elkies28.K28Z001.datum960.exponent Elkies28.K28Z001.datum961.exponent Elkies28.K28Z001.datum962.exponent
    Elkies28.K28Z001.datum960.root Elkies28.K28Z001.datum961.root Elkies28.K28Z001.datum962.root
    49377 49378 49379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum960 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum960 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum960 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum961 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum961 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum961 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum962 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum962 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum962 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141889) =
      [(49377, 2), (49378, 2), (49379, 2)])

/-- Fully split scalar CSR row 141890, above 604829. -/
theorem row_141890 : ordinaryPi (FullData.A.row (141890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 604829) := ⟨Elkies28.K28Z001.datum963.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141890 : Fin 149155) 604829
    Elkies28.K28Z001.datum963.translatedRoot Elkies28.K28Z001.datum964.translatedRoot Elkies28.K28Z001.datum965.translatedRoot
    Elkies28.K28Z001.datum963.exponent Elkies28.K28Z001.datum964.exponent Elkies28.K28Z001.datum965.exponent
    Elkies28.K28Z001.datum963.root Elkies28.K28Z001.datum964.root Elkies28.K28Z001.datum965.root
    49380 49381 49382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum963 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum963 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum963 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum964 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum964 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum964 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum965 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum965 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum965 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141890) =
      [(49380, 2), (49381, 2), (49382, 2)])

/-- Fully split scalar CSR row 141891, above 604867. -/
theorem row_141891 : ordinaryPi (FullData.A.row (141891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 604867) := ⟨Elkies28.K28Z001.datum968.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141891 : Fin 149155) 604867
    Elkies28.K28Z001.datum968.translatedRoot Elkies28.K28Z001.datum969.translatedRoot Elkies28.K28Z001.datum970.translatedRoot
    Elkies28.K28Z001.datum968.exponent Elkies28.K28Z001.datum969.exponent Elkies28.K28Z001.datum970.exponent
    Elkies28.K28Z001.datum968.root Elkies28.K28Z001.datum969.root Elkies28.K28Z001.datum970.root
    49385 49386 49387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum968 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum968 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum968 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum969 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum969 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum969 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum970 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum970 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum970 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141891) =
      [(49385, 2), (49386, 2), (49387, 2)])

/-- Fully split scalar CSR row 141892, above 604931. -/
theorem row_141892 : ordinaryPi (FullData.A.row (141892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 604931) := ⟨Elkies28.K28Z001.datum973.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141892 : Fin 149155) 604931
    Elkies28.K28Z001.datum973.translatedRoot Elkies28.K28Z001.datum974.translatedRoot Elkies28.K28Z001.datum975.translatedRoot
    Elkies28.K28Z001.datum973.exponent Elkies28.K28Z001.datum974.exponent Elkies28.K28Z001.datum975.exponent
    Elkies28.K28Z001.datum973.root Elkies28.K28Z001.datum974.root Elkies28.K28Z001.datum975.root
    49390 49391 49392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum973 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum973 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum973 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum974 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum974 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum974 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum975 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum975 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum975 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141892) =
      [(49390, 2), (49391, 2), (49392, 2)])

/-- Fully split scalar CSR row 141893, above 605039. -/
theorem row_141893 : ordinaryPi (FullData.A.row (141893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605039) := ⟨Elkies28.K28Z001.datum980.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141893 : Fin 149155) 605039
    Elkies28.K28Z001.datum980.translatedRoot Elkies28.K28Z001.datum981.translatedRoot Elkies28.K28Z001.datum982.translatedRoot
    Elkies28.K28Z001.datum980.exponent Elkies28.K28Z001.datum981.exponent Elkies28.K28Z001.datum982.exponent
    Elkies28.K28Z001.datum980.root Elkies28.K28Z001.datum981.root Elkies28.K28Z001.datum982.root
    49397 49398 49399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum980 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum980 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum980 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum981 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum981 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum981 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum982 ∈ Elkies28.K28C246.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum982 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum982 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141893) =
      [(49397, 2), (49398, 2), (49399, 2)])

/-- Fully split scalar CSR row 141894, above 605113. -/
theorem row_141894 : ordinaryPi (FullData.A.row (141894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605113) := ⟨Elkies28.K28Z001.datum984.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141894 : Fin 149155) 605113
    Elkies28.K28Z001.datum984.translatedRoot Elkies28.K28Z001.datum985.translatedRoot Elkies28.K28Z001.datum986.translatedRoot
    Elkies28.K28Z001.datum984.exponent Elkies28.K28Z001.datum985.exponent Elkies28.K28Z001.datum986.exponent
    Elkies28.K28Z001.datum984.root Elkies28.K28Z001.datum985.root Elkies28.K28Z001.datum986.root
    49401 49402 49403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum984 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum984 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum984 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum985 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum985 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum985 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum986 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum986 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum986 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141894) =
      [(49401, 2), (49402, 2), (49403, 2)])

/-- Fully split scalar CSR row 141895, above 605147. -/
theorem row_141895 : ordinaryPi (FullData.A.row (141895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605147) := ⟨Elkies28.K28Z001.datum987.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141895 : Fin 149155) 605147
    Elkies28.K28Z001.datum987.translatedRoot Elkies28.K28Z001.datum988.translatedRoot Elkies28.K28Z001.datum989.translatedRoot
    Elkies28.K28Z001.datum987.exponent Elkies28.K28Z001.datum988.exponent Elkies28.K28Z001.datum989.exponent
    Elkies28.K28Z001.datum987.root Elkies28.K28Z001.datum988.root Elkies28.K28Z001.datum989.root
    49404 49405 49406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum987 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum987 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum987 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum988 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum988 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum988 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum989 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum989 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum989 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141895) =
      [(49404, 2), (49405, 2), (49406, 2)])

/-- Fully split scalar CSR row 141896, above 605221. -/
theorem row_141896 : ordinaryPi (FullData.A.row (141896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605221) := ⟨Elkies28.K28Z001.datum992.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141896 : Fin 149155) 605221
    Elkies28.K28Z001.datum992.translatedRoot Elkies28.K28Z001.datum993.translatedRoot Elkies28.K28Z001.datum994.translatedRoot
    Elkies28.K28Z001.datum992.exponent Elkies28.K28Z001.datum993.exponent Elkies28.K28Z001.datum994.exponent
    Elkies28.K28Z001.datum992.root Elkies28.K28Z001.datum993.root Elkies28.K28Z001.datum994.root
    49409 49410 49411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum992 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum992 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum992 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum993 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum993 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum993 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum994 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum994 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum994 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141896) =
      [(49409, 2), (49410, 2), (49411, 2)])

/-- Fully split scalar CSR row 141897, above 605239. -/
theorem row_141897 : ordinaryPi (FullData.A.row (141897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605239) := ⟨Elkies28.K28Z001.datum996.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141897 : Fin 149155) 605239
    Elkies28.K28Z001.datum996.translatedRoot Elkies28.K28Z001.datum997.translatedRoot Elkies28.K28Z001.datum998.translatedRoot
    Elkies28.K28Z001.datum996.exponent Elkies28.K28Z001.datum997.exponent Elkies28.K28Z001.datum998.exponent
    Elkies28.K28Z001.datum996.root Elkies28.K28Z001.datum997.root Elkies28.K28Z001.datum998.root
    49413 49414 49415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum996 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum996 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum996 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum997 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum997 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum997 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum998 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum998 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum998 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141897) =
      [(49413, 2), (49414, 2), (49415, 2)])

/-- Fully split scalar CSR row 141898, above 605249. -/
theorem row_141898 : ordinaryPi (FullData.A.row (141898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605249) := ⟨Elkies28.K28Z001.datum999.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141898 : Fin 149155) 605249
    Elkies28.K28Z001.datum999.translatedRoot Elkies28.K28Z002.datum000.translatedRoot Elkies28.K28Z002.datum001.translatedRoot
    Elkies28.K28Z001.datum999.exponent Elkies28.K28Z002.datum000.exponent Elkies28.K28Z002.datum001.exponent
    Elkies28.K28Z001.datum999.root Elkies28.K28Z002.datum000.root Elkies28.K28Z002.datum001.root
    49416 49417 49418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum999 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum999 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum999 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum000 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum000 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum000 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum001 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum001 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum001 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141898) =
      [(49416, 2), (49417, 2), (49418, 2)])

/-- Fully split scalar CSR row 141899, above 605309. -/
theorem row_141899 : ordinaryPi (FullData.A.row (141899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605309) := ⟨Elkies28.K28Z002.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141899 : Fin 149155) 605309
    Elkies28.K28Z002.datum003.translatedRoot Elkies28.K28Z002.datum004.translatedRoot Elkies28.K28Z002.datum005.translatedRoot
    Elkies28.K28Z002.datum003.exponent Elkies28.K28Z002.datum004.exponent Elkies28.K28Z002.datum005.exponent
    Elkies28.K28Z002.datum003.root Elkies28.K28Z002.datum004.root Elkies28.K28Z002.datum005.root
    49420 49421 49422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum003 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum003 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum004 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum004 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum004 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum005 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum005 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum005 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141899) =
      [(49420, 2), (49421, 2), (49422, 2)])

/-- Fully split scalar CSR row 141900, above 605329. -/
theorem row_141900 : ordinaryPi (FullData.A.row (141900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605329) := ⟨Elkies28.K28Z002.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141900 : Fin 149155) 605329
    Elkies28.K28Z002.datum007.translatedRoot Elkies28.K28Z002.datum008.translatedRoot Elkies28.K28Z002.datum009.translatedRoot
    Elkies28.K28Z002.datum007.exponent Elkies28.K28Z002.datum008.exponent Elkies28.K28Z002.datum009.exponent
    Elkies28.K28Z002.datum007.root Elkies28.K28Z002.datum008.root Elkies28.K28Z002.datum009.root
    49424 49425 49426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum007 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum007 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum008 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum008 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum008 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum009 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum009 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141900) =
      [(49424, 2), (49425, 2), (49426, 2)])

/-- Fully split scalar CSR row 141901, above 605477. -/
theorem row_141901 : ordinaryPi (FullData.A.row (141901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605477) := ⟨Elkies28.K28Z002.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141901 : Fin 149155) 605477
    Elkies28.K28Z002.datum015.translatedRoot Elkies28.K28Z002.datum016.translatedRoot Elkies28.K28Z002.datum017.translatedRoot
    Elkies28.K28Z002.datum015.exponent Elkies28.K28Z002.datum016.exponent Elkies28.K28Z002.datum017.exponent
    Elkies28.K28Z002.datum015.root Elkies28.K28Z002.datum016.root Elkies28.K28Z002.datum017.root
    49432 49433 49434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum015 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum015 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum016 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum016 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum017 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum017 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum017 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141901) =
      [(49432, 2), (49433, 2), (49434, 2)])

/-- Fully split scalar CSR row 141902, above 605573. -/
theorem row_141902 : ordinaryPi (FullData.A.row (141902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605573) := ⟨Elkies28.K28Z002.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141902 : Fin 149155) 605573
    Elkies28.K28Z002.datum022.translatedRoot Elkies28.K28Z002.datum023.translatedRoot Elkies28.K28Z002.datum024.translatedRoot
    Elkies28.K28Z002.datum022.exponent Elkies28.K28Z002.datum023.exponent Elkies28.K28Z002.datum024.exponent
    Elkies28.K28Z002.datum022.root Elkies28.K28Z002.datum023.root Elkies28.K28Z002.datum024.root
    49439 49440 49441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum022 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum022 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum023 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum023 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum024 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum024 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141902) =
      [(49439, 2), (49440, 2), (49441, 2)])

/-- Fully split scalar CSR row 141903, above 605609. -/
theorem row_141903 : ordinaryPi (FullData.A.row (141903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605609) := ⟨Elkies28.K28Z002.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141903 : Fin 149155) 605609
    Elkies28.K28Z002.datum028.translatedRoot Elkies28.K28Z002.datum029.translatedRoot Elkies28.K28Z002.datum030.translatedRoot
    Elkies28.K28Z002.datum028.exponent Elkies28.K28Z002.datum029.exponent Elkies28.K28Z002.datum030.exponent
    Elkies28.K28Z002.datum028.root Elkies28.K28Z002.datum029.root Elkies28.K28Z002.datum030.root
    49445 49446 49447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum028 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum028 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum028 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum029 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum029 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum029 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum030 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum030 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141903) =
      [(49445, 2), (49446, 2), (49447, 2)])

/-- Fully split scalar CSR row 141904, above 605707. -/
theorem row_141904 : ordinaryPi (FullData.A.row (141904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605707) := ⟨Elkies28.K28Z002.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141904 : Fin 149155) 605707
    Elkies28.K28Z002.datum035.translatedRoot Elkies28.K28Z002.datum036.translatedRoot Elkies28.K28Z002.datum037.translatedRoot
    Elkies28.K28Z002.datum035.exponent Elkies28.K28Z002.datum036.exponent Elkies28.K28Z002.datum037.exponent
    Elkies28.K28Z002.datum035.root Elkies28.K28Z002.datum036.root Elkies28.K28Z002.datum037.root
    49452 49453 49454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum035 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum035 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum035 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum036 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum036 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum036 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum037 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum037 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum037 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141904) =
      [(49452, 2), (49453, 2), (49454, 2)])

/-- Fully split scalar CSR row 141905, above 605779. -/
theorem row_141905 : ordinaryPi (FullData.A.row (141905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605779) := ⟨Elkies28.K28Z002.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141905 : Fin 149155) 605779
    Elkies28.K28Z002.datum038.translatedRoot Elkies28.K28Z002.datum039.translatedRoot Elkies28.K28Z002.datum040.translatedRoot
    Elkies28.K28Z002.datum038.exponent Elkies28.K28Z002.datum039.exponent Elkies28.K28Z002.datum040.exponent
    Elkies28.K28Z002.datum038.root Elkies28.K28Z002.datum039.root Elkies28.K28Z002.datum040.root
    49455 49456 49457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum038 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum038 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum038 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum039 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum039 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum039 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum040 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum040 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141905) =
      [(49455, 2), (49456, 2), (49457, 2)])

/-- Fully split scalar CSR row 141906, above 605861. -/
theorem row_141906 : ordinaryPi (FullData.A.row (141906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605861) := ⟨Elkies28.K28Z002.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141906 : Fin 149155) 605861
    Elkies28.K28Z002.datum044.translatedRoot Elkies28.K28Z002.datum045.translatedRoot Elkies28.K28Z002.datum046.translatedRoot
    Elkies28.K28Z002.datum044.exponent Elkies28.K28Z002.datum045.exponent Elkies28.K28Z002.datum046.exponent
    Elkies28.K28Z002.datum044.root Elkies28.K28Z002.datum045.root Elkies28.K28Z002.datum046.root
    49461 49462 49463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum044 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum044 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum044 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum045 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum045 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum045 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum046 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum046 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141906) =
      [(49461, 2), (49462, 2), (49463, 2)])

/-- Fully split scalar CSR row 141907, above 605921. -/
theorem row_141907 : ordinaryPi (FullData.A.row (141907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 605921) := ⟨Elkies28.K28Z002.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141907 : Fin 149155) 605921
    Elkies28.K28Z002.datum050.translatedRoot Elkies28.K28Z002.datum051.translatedRoot Elkies28.K28Z002.datum052.translatedRoot
    Elkies28.K28Z002.datum050.exponent Elkies28.K28Z002.datum051.exponent Elkies28.K28Z002.datum052.exponent
    Elkies28.K28Z002.datum050.root Elkies28.K28Z002.datum051.root Elkies28.K28Z002.datum052.root
    49467 49468 49469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum050 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum050 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum050 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum051 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum051 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum052 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum052 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum052 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141907) =
      [(49467, 2), (49468, 2), (49469, 2)])

/-- Fully split scalar CSR row 141908, above 606173. -/
theorem row_141908 : ordinaryPi (FullData.A.row (141908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 606173) := ⟨Elkies28.K28Z002.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141908 : Fin 149155) 606173
    Elkies28.K28Z002.datum066.translatedRoot Elkies28.K28Z002.datum067.translatedRoot Elkies28.K28Z002.datum068.translatedRoot
    Elkies28.K28Z002.datum066.exponent Elkies28.K28Z002.datum067.exponent Elkies28.K28Z002.datum068.exponent
    Elkies28.K28Z002.datum066.root Elkies28.K28Z002.datum067.root Elkies28.K28Z002.datum068.root
    49483 49484 49485
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum066 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum066 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum067 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum067 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum068 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum068 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49485, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141908) =
      [(49483, 2), (49484, 2), (49485, 2)])

/-- Fully split scalar CSR row 141909, above 606223. -/
theorem row_141909 : ordinaryPi (FullData.A.row (141909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 606223) := ⟨Elkies28.K28Z002.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141909 : Fin 149155) 606223
    Elkies28.K28Z002.datum070.translatedRoot Elkies28.K28Z002.datum071.translatedRoot Elkies28.K28Z002.datum072.translatedRoot
    Elkies28.K28Z002.datum070.exponent Elkies28.K28Z002.datum071.exponent Elkies28.K28Z002.datum072.exponent
    Elkies28.K28Z002.datum070.root Elkies28.K28Z002.datum071.root Elkies28.K28Z002.datum072.root
    49487 49488 49489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum070 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum070 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum071 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum071 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum072 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum072 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141909) =
      [(49487, 2), (49488, 2), (49489, 2)])

/-- Fully split scalar CSR row 141910, above 606241. -/
theorem row_141910 : ordinaryPi (FullData.A.row (141910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 606241) := ⟨Elkies28.K28Z002.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141910 : Fin 149155) 606241
    Elkies28.K28Z002.datum073.translatedRoot Elkies28.K28Z002.datum074.translatedRoot Elkies28.K28Z002.datum075.translatedRoot
    Elkies28.K28Z002.datum073.exponent Elkies28.K28Z002.datum074.exponent Elkies28.K28Z002.datum075.exponent
    Elkies28.K28Z002.datum073.root Elkies28.K28Z002.datum074.root Elkies28.K28Z002.datum075.root
    49490 49491 49492
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum073 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum073 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum074 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum074 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum075 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum075 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49492, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141910) =
      [(49490, 2), (49491, 2), (49492, 2)])

/-- Fully split scalar CSR row 141911, above 606251. -/
theorem row_141911 : ordinaryPi (FullData.A.row (141911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 606251) := ⟨Elkies28.K28Z002.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141911 : Fin 149155) 606251
    Elkies28.K28Z002.datum077.translatedRoot Elkies28.K28Z002.datum078.translatedRoot Elkies28.K28Z002.datum079.translatedRoot
    Elkies28.K28Z002.datum077.exponent Elkies28.K28Z002.datum078.exponent Elkies28.K28Z002.datum079.exponent
    Elkies28.K28Z002.datum077.root Elkies28.K28Z002.datum078.root Elkies28.K28Z002.datum079.root
    49494 49495 49496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum077 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum077 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum078 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum078 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum079 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum079 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum079 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141911) =
      [(49494, 2), (49495, 2), (49496, 2)])

/-- Fully split scalar CSR row 141912, above 606503. -/
theorem row_141912 : ordinaryPi (FullData.A.row (141912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 606503) := ⟨Elkies28.K28Z002.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141912 : Fin 149155) 606503
    Elkies28.K28Z002.datum085.translatedRoot Elkies28.K28Z002.datum086.translatedRoot Elkies28.K28Z002.datum087.translatedRoot
    Elkies28.K28Z002.datum085.exponent Elkies28.K28Z002.datum086.exponent Elkies28.K28Z002.datum087.exponent
    Elkies28.K28Z002.datum085.root Elkies28.K28Z002.datum086.root Elkies28.K28Z002.datum087.root
    49502 49503 49504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum085 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum085 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum086 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum086 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum087 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum087 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141912) =
      [(49502, 2), (49503, 2), (49504, 2)])

/-- Fully split scalar CSR row 141913, above 606581. -/
theorem row_141913 : ordinaryPi (FullData.A.row (141913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 606581) := ⟨Elkies28.K28Z002.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141913 : Fin 149155) 606581
    Elkies28.K28Z002.datum091.translatedRoot Elkies28.K28Z002.datum092.translatedRoot Elkies28.K28Z002.datum093.translatedRoot
    Elkies28.K28Z002.datum091.exponent Elkies28.K28Z002.datum092.exponent Elkies28.K28Z002.datum093.exponent
    Elkies28.K28Z002.datum091.root Elkies28.K28Z002.datum092.root Elkies28.K28Z002.datum093.root
    49508 49509 49510
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum091 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum091 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum092 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum092 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum093 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum093 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49510, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141913) =
      [(49508, 2), (49509, 2), (49510, 2)])

/-- Fully split scalar CSR row 141914, above 606857. -/
theorem row_141914 : ordinaryPi (FullData.A.row (141914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 606857) := ⟨Elkies28.K28Z002.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141914 : Fin 149155) 606857
    Elkies28.K28Z002.datum103.translatedRoot Elkies28.K28Z002.datum104.translatedRoot Elkies28.K28Z002.datum105.translatedRoot
    Elkies28.K28Z002.datum103.exponent Elkies28.K28Z002.datum104.exponent Elkies28.K28Z002.datum105.exponent
    Elkies28.K28Z002.datum103.root Elkies28.K28Z002.datum104.root Elkies28.K28Z002.datum105.root
    49520 49521 49522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum103 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum103 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum104 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum104 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum104 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum105 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum105 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141914) =
      [(49520, 2), (49521, 2), (49522, 2)])

/-- Fully split scalar CSR row 141915, above 607003. -/
theorem row_141915 : ordinaryPi (FullData.A.row (141915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 607003) := ⟨Elkies28.K28Z002.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141915 : Fin 149155) 607003
    Elkies28.K28Z002.datum112.translatedRoot Elkies28.K28Z002.datum113.translatedRoot Elkies28.K28Z002.datum114.translatedRoot
    Elkies28.K28Z002.datum112.exponent Elkies28.K28Z002.datum113.exponent Elkies28.K28Z002.datum114.exponent
    Elkies28.K28Z002.datum112.root Elkies28.K28Z002.datum113.root Elkies28.K28Z002.datum114.root
    49529 49530 49531
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum112 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum112 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum113 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum113 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum113 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum114 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum114 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49531, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141915) =
      [(49529, 2), (49530, 2), (49531, 2)])

/-- Fully split scalar CSR row 141916, above 607129. -/
theorem row_141916 : ordinaryPi (FullData.A.row (141916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 607129) := ⟨Elkies28.K28Z002.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141916 : Fin 149155) 607129
    Elkies28.K28Z002.datum123.translatedRoot Elkies28.K28Z002.datum124.translatedRoot Elkies28.K28Z002.datum125.translatedRoot
    Elkies28.K28Z002.datum123.exponent Elkies28.K28Z002.datum124.exponent Elkies28.K28Z002.datum125.exponent
    Elkies28.K28Z002.datum123.root Elkies28.K28Z002.datum124.root Elkies28.K28Z002.datum125.root
    49540 49541 49542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum123 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum123 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum123 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum124 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum124 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum124 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum125 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum125 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141916) =
      [(49540, 2), (49541, 2), (49542, 2)])

/-- Fully split scalar CSR row 141917, above 607153. -/
theorem row_141917 : ordinaryPi (FullData.A.row (141917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 607153) := ⟨Elkies28.K28Z002.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141917 : Fin 149155) 607153
    Elkies28.K28Z002.datum126.translatedRoot Elkies28.K28Z002.datum127.translatedRoot Elkies28.K28Z002.datum128.translatedRoot
    Elkies28.K28Z002.datum126.exponent Elkies28.K28Z002.datum127.exponent Elkies28.K28Z002.datum128.exponent
    Elkies28.K28Z002.datum126.root Elkies28.K28Z002.datum127.root Elkies28.K28Z002.datum128.root
    49543 49544 49545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum126 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum126 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum127 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum127 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum128 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum128 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141917) =
      [(49543, 2), (49544, 2), (49545, 2)])

/-- Fully split scalar CSR row 141918, above 607253. -/
theorem row_141918 : ordinaryPi (FullData.A.row (141918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 607253) := ⟨Elkies28.K28Z002.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141918 : Fin 149155) 607253
    Elkies28.K28Z002.datum133.translatedRoot Elkies28.K28Z002.datum134.translatedRoot Elkies28.K28Z002.datum135.translatedRoot
    Elkies28.K28Z002.datum133.exponent Elkies28.K28Z002.datum134.exponent Elkies28.K28Z002.datum135.exponent
    Elkies28.K28Z002.datum133.root Elkies28.K28Z002.datum134.root Elkies28.K28Z002.datum135.root
    49550 49551 49552
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum133 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum133 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum134 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum134 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum135 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum135 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49552, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141918) =
      [(49550, 2), (49551, 2), (49552, 2)])

/-- Fully split scalar CSR row 141919, above 607301. -/
theorem row_141919 : ordinaryPi (FullData.A.row (141919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 607301) := ⟨Elkies28.K28Z002.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141919 : Fin 149155) 607301
    Elkies28.K28Z002.datum137.translatedRoot Elkies28.K28Z002.datum138.translatedRoot Elkies28.K28Z002.datum139.translatedRoot
    Elkies28.K28Z002.datum137.exponent Elkies28.K28Z002.datum138.exponent Elkies28.K28Z002.datum139.exponent
    Elkies28.K28Z002.datum137.root Elkies28.K28Z002.datum138.root Elkies28.K28Z002.datum139.root
    49554 49555 49556
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum137 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum137 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum137 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum138 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum138 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum138 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum139 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum139 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49556, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141919) =
      [(49554, 2), (49555, 2), (49556, 2)])

/-- Fully split scalar CSR row 141920, above 607471. -/
theorem row_141920 : ordinaryPi (FullData.A.row (141920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 607471) := ⟨Elkies28.K28Z002.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141920 : Fin 149155) 607471
    Elkies28.K28Z002.datum149.translatedRoot Elkies28.K28Z002.datum150.translatedRoot Elkies28.K28Z002.datum151.translatedRoot
    Elkies28.K28Z002.datum149.exponent Elkies28.K28Z002.datum150.exponent Elkies28.K28Z002.datum151.exponent
    Elkies28.K28Z002.datum149.root Elkies28.K28Z002.datum150.root Elkies28.K28Z002.datum151.root
    49566 49567 49568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum149 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum149 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum150 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum150 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum151 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum151 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum151 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141920) =
      [(49566, 2), (49567, 2), (49568, 2)])

/-- Fully split scalar CSR row 141921, above 607549. -/
theorem row_141921 : ordinaryPi (FullData.A.row (141921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 607549) := ⟨Elkies28.K28Z002.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141921 : Fin 149155) 607549
    Elkies28.K28Z002.datum153.translatedRoot Elkies28.K28Z002.datum154.translatedRoot Elkies28.K28Z002.datum155.translatedRoot
    Elkies28.K28Z002.datum153.exponent Elkies28.K28Z002.datum154.exponent Elkies28.K28Z002.datum155.exponent
    Elkies28.K28Z002.datum153.root Elkies28.K28Z002.datum154.root Elkies28.K28Z002.datum155.root
    49570 49571 49572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum153 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum153 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum153 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum154 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum154 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum154 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum155 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum155 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141921) =
      [(49570, 2), (49571, 2), (49572, 2)])

/-- Fully split scalar CSR row 141922, above 607627. -/
theorem row_141922 : ordinaryPi (FullData.A.row (141922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 607627) := ⟨Elkies28.K28Z002.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141922 : Fin 149155) 607627
    Elkies28.K28Z002.datum157.translatedRoot Elkies28.K28Z002.datum158.translatedRoot Elkies28.K28Z002.datum159.translatedRoot
    Elkies28.K28Z002.datum157.exponent Elkies28.K28Z002.datum158.exponent Elkies28.K28Z002.datum159.exponent
    Elkies28.K28Z002.datum157.root Elkies28.K28Z002.datum158.root Elkies28.K28Z002.datum159.root
    49574 49575 49576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum157 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum157 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum157 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum158 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum158 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum158 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum159 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum159 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141922) =
      [(49574, 2), (49575, 2), (49576, 2)])

/-- Fully split scalar CSR row 141923, above 607951. -/
theorem row_141923 : ordinaryPi (FullData.A.row (141923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 607951) := ⟨Elkies28.K28Z002.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141923 : Fin 149155) 607951
    Elkies28.K28Z002.datum178.translatedRoot Elkies28.K28Z002.datum179.translatedRoot Elkies28.K28Z002.datum180.translatedRoot
    Elkies28.K28Z002.datum178.exponent Elkies28.K28Z002.datum179.exponent Elkies28.K28Z002.datum180.exponent
    Elkies28.K28Z002.datum178.root Elkies28.K28Z002.datum179.root Elkies28.K28Z002.datum180.root
    49595 49596 49597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum178 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum178 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum179 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum179 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum180 ∈ Elkies28.K28C247.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum180 ∈ Elkies28.K28T00N030.rawData := by
        rw [Elkies28.K28T00N030.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141923) =
      [(49595, 2), (49596, 2), (49597, 2)])

/-- Fully split scalar CSR row 141924, above 608087. -/
theorem row_141924 : ordinaryPi (FullData.A.row (141924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608087) := ⟨Elkies28.K28Z002.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141924 : Fin 149155) 608087
    Elkies28.K28Z002.datum185.translatedRoot Elkies28.K28Z002.datum186.translatedRoot Elkies28.K28Z002.datum187.translatedRoot
    Elkies28.K28Z002.datum185.exponent Elkies28.K28Z002.datum186.exponent Elkies28.K28Z002.datum187.exponent
    Elkies28.K28Z002.datum185.root Elkies28.K28Z002.datum186.root Elkies28.K28Z002.datum187.root
    49602 49603 49604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum185 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum185 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum185 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum186 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum186 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum187 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum187 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141924) =
      [(49602, 2), (49603, 2), (49604, 2)])

/-- Fully split scalar CSR row 141925, above 608117. -/
theorem row_141925 : ordinaryPi (FullData.A.row (141925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608117) := ⟨Elkies28.K28Z002.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141925 : Fin 149155) 608117
    Elkies28.K28Z002.datum189.translatedRoot Elkies28.K28Z002.datum190.translatedRoot Elkies28.K28Z002.datum191.translatedRoot
    Elkies28.K28Z002.datum189.exponent Elkies28.K28Z002.datum190.exponent Elkies28.K28Z002.datum191.exponent
    Elkies28.K28Z002.datum189.root Elkies28.K28Z002.datum190.root Elkies28.K28Z002.datum191.root
    49606 49607 49608
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum189 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum189 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum190 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum190 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum191 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum191 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49608, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141925) =
      [(49606, 2), (49607, 2), (49608, 2)])

/-- Fully split scalar CSR row 141926, above 608177. -/
theorem row_141926 : ordinaryPi (FullData.A.row (141926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608177) := ⟨Elkies28.K28Z002.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141926 : Fin 149155) 608177
    Elkies28.K28Z002.datum194.translatedRoot Elkies28.K28Z002.datum195.translatedRoot Elkies28.K28Z002.datum196.translatedRoot
    Elkies28.K28Z002.datum194.exponent Elkies28.K28Z002.datum195.exponent Elkies28.K28Z002.datum196.exponent
    Elkies28.K28Z002.datum194.root Elkies28.K28Z002.datum195.root Elkies28.K28Z002.datum196.root
    49611 49612 49613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum194 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum194 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum195 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum195 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum196 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum196 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141926) =
      [(49611, 2), (49612, 2), (49613, 2)])

/-- Fully split scalar CSR row 141927, above 608269. -/
theorem row_141927 : ordinaryPi (FullData.A.row (141927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608269) := ⟨Elkies28.K28Z002.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141927 : Fin 149155) 608269
    Elkies28.K28Z002.datum197.translatedRoot Elkies28.K28Z002.datum198.translatedRoot Elkies28.K28Z002.datum199.translatedRoot
    Elkies28.K28Z002.datum197.exponent Elkies28.K28Z002.datum198.exponent Elkies28.K28Z002.datum199.exponent
    Elkies28.K28Z002.datum197.root Elkies28.K28Z002.datum198.root Elkies28.K28Z002.datum199.root
    49614 49615 49616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum197 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum197 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum197 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum198 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum198 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum198 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum199 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum199 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum199 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141927) =
      [(49614, 2), (49615, 2), (49616, 2)])

/-- Fully split scalar CSR row 141928, above 608357. -/
theorem row_141928 : ordinaryPi (FullData.A.row (141928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608357) := ⟨Elkies28.K28Z002.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141928 : Fin 149155) 608357
    Elkies28.K28Z002.datum202.translatedRoot Elkies28.K28Z002.datum203.translatedRoot Elkies28.K28Z002.datum204.translatedRoot
    Elkies28.K28Z002.datum202.exponent Elkies28.K28Z002.datum203.exponent Elkies28.K28Z002.datum204.exponent
    Elkies28.K28Z002.datum202.root Elkies28.K28Z002.datum203.root Elkies28.K28Z002.datum204.root
    49619 49620 49621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum202 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum202 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum203 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum203 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum204 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum204 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141928) =
      [(49619, 2), (49620, 2), (49621, 2)])

/-- Fully split scalar CSR row 141929, above 608359. -/
theorem row_141929 : ordinaryPi (FullData.A.row (141929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608359) := ⟨Elkies28.K28Z002.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141929 : Fin 149155) 608359
    Elkies28.K28Z002.datum205.translatedRoot Elkies28.K28Z002.datum206.translatedRoot Elkies28.K28Z002.datum207.translatedRoot
    Elkies28.K28Z002.datum205.exponent Elkies28.K28Z002.datum206.exponent Elkies28.K28Z002.datum207.exponent
    Elkies28.K28Z002.datum205.root Elkies28.K28Z002.datum206.root Elkies28.K28Z002.datum207.root
    49622 49623 49624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum205 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum205 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum206 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum206 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum207 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum207 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141929) =
      [(49622, 2), (49623, 2), (49624, 2)])

/-- Fully split scalar CSR row 141930, above 608431. -/
theorem row_141930 : ordinaryPi (FullData.A.row (141930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608431) := ⟨Elkies28.K28Z002.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141930 : Fin 149155) 608431
    Elkies28.K28Z002.datum213.translatedRoot Elkies28.K28Z002.datum214.translatedRoot Elkies28.K28Z002.datum215.translatedRoot
    Elkies28.K28Z002.datum213.exponent Elkies28.K28Z002.datum214.exponent Elkies28.K28Z002.datum215.exponent
    Elkies28.K28Z002.datum213.root Elkies28.K28Z002.datum214.root Elkies28.K28Z002.datum215.root
    49630 49631 49632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum213 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum213 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum213 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum214 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum214 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum215 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum215 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141930) =
      [(49630, 2), (49631, 2), (49632, 2)])

/-- Fully split scalar CSR row 141931, above 608677. -/
theorem row_141931 : ordinaryPi (FullData.A.row (141931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608677) := ⟨Elkies28.K28Z002.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141931 : Fin 149155) 608677
    Elkies28.K28Z002.datum230.translatedRoot Elkies28.K28Z002.datum231.translatedRoot Elkies28.K28Z002.datum232.translatedRoot
    Elkies28.K28Z002.datum230.exponent Elkies28.K28Z002.datum231.exponent Elkies28.K28Z002.datum232.exponent
    Elkies28.K28Z002.datum230.root Elkies28.K28Z002.datum231.root Elkies28.K28Z002.datum232.root
    49647 49648 49649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum230 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum230 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum230 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum231 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum231 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum231 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum232 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum232 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141931) =
      [(49647, 2), (49648, 2), (49649, 2)])

/-- Fully split scalar CSR row 141932, above 608737. -/
theorem row_141932 : ordinaryPi (FullData.A.row (141932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608737) := ⟨Elkies28.K28Z002.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141932 : Fin 149155) 608737
    Elkies28.K28Z002.datum233.translatedRoot Elkies28.K28Z002.datum234.translatedRoot Elkies28.K28Z002.datum235.translatedRoot
    Elkies28.K28Z002.datum233.exponent Elkies28.K28Z002.datum234.exponent Elkies28.K28Z002.datum235.exponent
    Elkies28.K28Z002.datum233.root Elkies28.K28Z002.datum234.root Elkies28.K28Z002.datum235.root
    49650 49651 49652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum233 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum233 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum233 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum234 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum234 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum234 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum235 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum235 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum235 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141932) =
      [(49650, 2), (49651, 2), (49652, 2)])

/-- Fully split scalar CSR row 141933, above 608843. -/
theorem row_141933 : ordinaryPi (FullData.A.row (141933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608843) := ⟨Elkies28.K28Z002.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141933 : Fin 149155) 608843
    Elkies28.K28Z002.datum239.translatedRoot Elkies28.K28Z002.datum240.translatedRoot Elkies28.K28Z002.datum241.translatedRoot
    Elkies28.K28Z002.datum239.exponent Elkies28.K28Z002.datum240.exponent Elkies28.K28Z002.datum241.exponent
    Elkies28.K28Z002.datum239.root Elkies28.K28Z002.datum240.root Elkies28.K28Z002.datum241.root
    49656 49657 49658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum239 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum239 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum240 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum240 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum241 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum241 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141933) =
      [(49656, 2), (49657, 2), (49658, 2)])

/-- Fully split scalar CSR row 141934, above 608897. -/
theorem row_141934 : ordinaryPi (FullData.A.row (141934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608897) := ⟨Elkies28.K28Z002.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141934 : Fin 149155) 608897
    Elkies28.K28Z002.datum245.translatedRoot Elkies28.K28Z002.datum246.translatedRoot Elkies28.K28Z002.datum247.translatedRoot
    Elkies28.K28Z002.datum245.exponent Elkies28.K28Z002.datum246.exponent Elkies28.K28Z002.datum247.exponent
    Elkies28.K28Z002.datum245.root Elkies28.K28Z002.datum246.root Elkies28.K28Z002.datum247.root
    49662 49663 49664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum245 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum245 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum246 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum246 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum247 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum247 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141934) =
      [(49662, 2), (49663, 2), (49664, 2)])

/-- Fully split scalar CSR row 141935, above 608899. -/
theorem row_141935 : ordinaryPi (FullData.A.row (141935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608899) := ⟨Elkies28.K28Z002.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141935 : Fin 149155) 608899
    Elkies28.K28Z002.datum248.translatedRoot Elkies28.K28Z002.datum249.translatedRoot Elkies28.K28Z002.datum250.translatedRoot
    Elkies28.K28Z002.datum248.exponent Elkies28.K28Z002.datum249.exponent Elkies28.K28Z002.datum250.exponent
    Elkies28.K28Z002.datum248.root Elkies28.K28Z002.datum249.root Elkies28.K28Z002.datum250.root
    49665 49666 49667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum248 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum248 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum249 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum249 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum250 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum250 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141935) =
      [(49665, 2), (49666, 2), (49667, 2)])

/-- Fully split scalar CSR row 141936, above 608987. -/
theorem row_141936 : ordinaryPi (FullData.A.row (141936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 608987) := ⟨Elkies28.K28Z002.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141936 : Fin 149155) 608987
    Elkies28.K28Z002.datum253.translatedRoot Elkies28.K28Z002.datum254.translatedRoot Elkies28.K28Z002.datum255.translatedRoot
    Elkies28.K28Z002.datum253.exponent Elkies28.K28Z002.datum254.exponent Elkies28.K28Z002.datum255.exponent
    Elkies28.K28Z002.datum253.root Elkies28.K28Z002.datum254.root Elkies28.K28Z002.datum255.root
    49670 49671 49672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum253 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum253 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum253 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum254 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum254 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum255 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum255 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141936) =
      [(49670, 2), (49671, 2), (49672, 2)])

/-- Fully split scalar CSR row 141937, above 609079. -/
theorem row_141937 : ordinaryPi (FullData.A.row (141937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609079) := ⟨Elkies28.K28Z002.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141937 : Fin 149155) 609079
    Elkies28.K28Z002.datum259.translatedRoot Elkies28.K28Z002.datum260.translatedRoot Elkies28.K28Z002.datum261.translatedRoot
    Elkies28.K28Z002.datum259.exponent Elkies28.K28Z002.datum260.exponent Elkies28.K28Z002.datum261.exponent
    Elkies28.K28Z002.datum259.root Elkies28.K28Z002.datum260.root Elkies28.K28Z002.datum261.root
    49676 49677 49678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum259 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum259 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum260 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum260 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum260 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum261 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum261 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141937) =
      [(49676, 2), (49677, 2), (49678, 2)])

/-- Fully split scalar CSR row 141938, above 609107. -/
theorem row_141938 : ordinaryPi (FullData.A.row (141938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609107) := ⟨Elkies28.K28Z002.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141938 : Fin 149155) 609107
    Elkies28.K28Z002.datum262.translatedRoot Elkies28.K28Z002.datum263.translatedRoot Elkies28.K28Z002.datum264.translatedRoot
    Elkies28.K28Z002.datum262.exponent Elkies28.K28Z002.datum263.exponent Elkies28.K28Z002.datum264.exponent
    Elkies28.K28Z002.datum262.root Elkies28.K28Z002.datum263.root Elkies28.K28Z002.datum264.root
    49679 49680 49681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum262 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum262 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum263 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum263 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum263 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum264 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum264 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141938) =
      [(49679, 2), (49680, 2), (49681, 2)])

/-- Fully split scalar CSR row 141939, above 609143. -/
theorem row_141939 : ordinaryPi (FullData.A.row (141939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609143) := ⟨Elkies28.K28Z002.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141939 : Fin 149155) 609143
    Elkies28.K28Z002.datum266.translatedRoot Elkies28.K28Z002.datum267.translatedRoot Elkies28.K28Z002.datum268.translatedRoot
    Elkies28.K28Z002.datum266.exponent Elkies28.K28Z002.datum267.exponent Elkies28.K28Z002.datum268.exponent
    Elkies28.K28Z002.datum266.root Elkies28.K28Z002.datum267.root Elkies28.K28Z002.datum268.root
    49683 49684 49685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum266 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum266 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum267 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum267 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum267 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum268 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum268 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141939) =
      [(49683, 2), (49684, 2), (49685, 2)])

/-- Fully split scalar CSR row 141940, above 609209. -/
theorem row_141940 : ordinaryPi (FullData.A.row (141940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609209) := ⟨Elkies28.K28Z002.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141940 : Fin 149155) 609209
    Elkies28.K28Z002.datum272.translatedRoot Elkies28.K28Z002.datum273.translatedRoot Elkies28.K28Z002.datum274.translatedRoot
    Elkies28.K28Z002.datum272.exponent Elkies28.K28Z002.datum273.exponent Elkies28.K28Z002.datum274.exponent
    Elkies28.K28Z002.datum272.root Elkies28.K28Z002.datum273.root Elkies28.K28Z002.datum274.root
    49689 49690 49691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum272 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum272 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum272 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum273 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum273 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum274 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum274 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141940) =
      [(49689, 2), (49690, 2), (49691, 2)])

/-- Fully split scalar CSR row 141941, above 609241. -/
theorem row_141941 : ordinaryPi (FullData.A.row (141941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609241) := ⟨Elkies28.K28Z002.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141941 : Fin 149155) 609241
    Elkies28.K28Z002.datum277.translatedRoot Elkies28.K28Z002.datum278.translatedRoot Elkies28.K28Z002.datum279.translatedRoot
    Elkies28.K28Z002.datum277.exponent Elkies28.K28Z002.datum278.exponent Elkies28.K28Z002.datum279.exponent
    Elkies28.K28Z002.datum277.root Elkies28.K28Z002.datum278.root Elkies28.K28Z002.datum279.root
    49694 49695 49696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum277 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum277 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum277 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum278 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum278 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum278 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum279 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum279 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141941) =
      [(49694, 2), (49695, 2), (49696, 2)])

/-- Fully split scalar CSR row 141942, above 609289. -/
theorem row_141942 : ordinaryPi (FullData.A.row (141942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609289) := ⟨Elkies28.K28Z002.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141942 : Fin 149155) 609289
    Elkies28.K28Z002.datum282.translatedRoot Elkies28.K28Z002.datum283.translatedRoot Elkies28.K28Z002.datum284.translatedRoot
    Elkies28.K28Z002.datum282.exponent Elkies28.K28Z002.datum283.exponent Elkies28.K28Z002.datum284.exponent
    Elkies28.K28Z002.datum282.root Elkies28.K28Z002.datum283.root Elkies28.K28Z002.datum284.root
    49699 49700 49701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum282 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum282 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum282 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum283 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum283 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum284 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum284 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141942) =
      [(49699, 2), (49700, 2), (49701, 2)])

/-- Fully split scalar CSR row 141943, above 609337. -/
theorem row_141943 : ordinaryPi (FullData.A.row (141943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609337) := ⟨Elkies28.K28Z002.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141943 : Fin 149155) 609337
    Elkies28.K28Z002.datum286.translatedRoot Elkies28.K28Z002.datum287.translatedRoot Elkies28.K28Z002.datum288.translatedRoot
    Elkies28.K28Z002.datum286.exponent Elkies28.K28Z002.datum287.exponent Elkies28.K28Z002.datum288.exponent
    Elkies28.K28Z002.datum286.root Elkies28.K28Z002.datum287.root Elkies28.K28Z002.datum288.root
    49703 49704 49705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum286 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum286 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum287 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum287 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum288 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum288 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141943) =
      [(49703, 2), (49704, 2), (49705, 2)])

/-- Fully split scalar CSR row 141944, above 609407. -/
theorem row_141944 : ordinaryPi (FullData.A.row (141944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609407) := ⟨Elkies28.K28Z002.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141944 : Fin 149155) 609407
    Elkies28.K28Z002.datum292.translatedRoot Elkies28.K28Z002.datum293.translatedRoot Elkies28.K28Z002.datum294.translatedRoot
    Elkies28.K28Z002.datum292.exponent Elkies28.K28Z002.datum293.exponent Elkies28.K28Z002.datum294.exponent
    Elkies28.K28Z002.datum292.root Elkies28.K28Z002.datum293.root Elkies28.K28Z002.datum294.root
    49709 49710 49711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum292 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum292 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum293 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum293 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum294 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum294 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141944) =
      [(49709, 2), (49710, 2), (49711, 2)])

/-- Fully split scalar CSR row 141945, above 609487. -/
theorem row_141945 : ordinaryPi (FullData.A.row (141945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609487) := ⟨Elkies28.K28Z002.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141945 : Fin 149155) 609487
    Elkies28.K28Z002.datum299.translatedRoot Elkies28.K28Z002.datum300.translatedRoot Elkies28.K28Z002.datum301.translatedRoot
    Elkies28.K28Z002.datum299.exponent Elkies28.K28Z002.datum300.exponent Elkies28.K28Z002.datum301.exponent
    Elkies28.K28Z002.datum299.root Elkies28.K28Z002.datum300.root Elkies28.K28Z002.datum301.root
    49716 49717 49718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum299 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum299 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum300 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum300 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum301 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum301 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141945) =
      [(49716, 2), (49717, 2), (49718, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
