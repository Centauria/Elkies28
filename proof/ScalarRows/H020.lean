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
/-- Fully split scalar CSR row 135646, above 128861. -/
theorem row_135646 : ordinaryPi (FullData.A.row (135646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128861) := ⟨Elkies28.K28R060.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135646 : Fin 149155) 128861
    Elkies28.K28R060.datum066.translatedRoot Elkies28.K28R060.datum067.translatedRoot Elkies28.K28R060.datum068.translatedRoot
    Elkies28.K28R060.datum066.exponent Elkies28.K28R060.datum067.exponent Elkies28.K28R060.datum068.exponent
    Elkies28.K28R060.datum066.root Elkies28.K28R060.datum067.root Elkies28.K28R060.datum068.root
    12083 12084 12085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum066 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum066 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum067 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum067 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum068 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum068 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135646) =
      [(12083, 2), (12084, 2), (12085, 2)])

/-- Fully split scalar CSR row 135647, above 128939. -/
theorem row_135647 : ordinaryPi (FullData.A.row (135647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128939) := ⟨Elkies28.K28R060.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135647 : Fin 149155) 128939
    Elkies28.K28R060.datum072.translatedRoot Elkies28.K28R060.datum073.translatedRoot Elkies28.K28R060.datum074.translatedRoot
    Elkies28.K28R060.datum072.exponent Elkies28.K28R060.datum073.exponent Elkies28.K28R060.datum074.exponent
    Elkies28.K28R060.datum072.root Elkies28.K28R060.datum073.root Elkies28.K28R060.datum074.root
    12089 12090 12091
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum072 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum072 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum073 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum073 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum074 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum074 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12091, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135647) =
      [(12089, 2), (12090, 2), (12091, 2)])

/-- Fully split scalar CSR row 135648, above 128971. -/
theorem row_135648 : ordinaryPi (FullData.A.row (135648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 128971) := ⟨Elkies28.K28R060.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135648 : Fin 149155) 128971
    Elkies28.K28R060.datum077.translatedRoot Elkies28.K28R060.datum078.translatedRoot Elkies28.K28R060.datum079.translatedRoot
    Elkies28.K28R060.datum077.exponent Elkies28.K28R060.datum078.exponent Elkies28.K28R060.datum079.exponent
    Elkies28.K28R060.datum077.root Elkies28.K28R060.datum078.root Elkies28.K28R060.datum079.root
    12094 12095 12096
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum077 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum077 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum078 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum078 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum079 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum079 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12096, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135648) =
      [(12094, 2), (12095, 2), (12096, 2)])

/-- Fully split scalar CSR row 135649, above 129001. -/
theorem row_135649 : ordinaryPi (FullData.A.row (135649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129001) := ⟨Elkies28.K28R060.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135649 : Fin 149155) 129001
    Elkies28.K28R060.datum082.translatedRoot Elkies28.K28R060.datum083.translatedRoot Elkies28.K28R060.datum084.translatedRoot
    Elkies28.K28R060.datum082.exponent Elkies28.K28R060.datum083.exponent Elkies28.K28R060.datum084.exponent
    Elkies28.K28R060.datum082.root Elkies28.K28R060.datum083.root Elkies28.K28R060.datum084.root
    12099 12100 12101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum082 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum082 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum083 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum083 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum084 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum084 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135649) =
      [(12099, 2), (12100, 2), (12101, 2)])

/-- Fully split scalar CSR row 135650, above 129097. -/
theorem row_135650 : ordinaryPi (FullData.A.row (135650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129097) := ⟨Elkies28.K28R060.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135650 : Fin 149155) 129097
    Elkies28.K28R060.datum089.translatedRoot Elkies28.K28R060.datum090.translatedRoot Elkies28.K28R060.datum091.translatedRoot
    Elkies28.K28R060.datum089.exponent Elkies28.K28R060.datum090.exponent Elkies28.K28R060.datum091.exponent
    Elkies28.K28R060.datum089.root Elkies28.K28R060.datum090.root Elkies28.K28R060.datum091.root
    12106 12107 12108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum089 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum089 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum090 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum090 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum091 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum091 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135650) =
      [(12106, 2), (12107, 2), (12108, 2)])

/-- Fully split scalar CSR row 135651, above 129209. -/
theorem row_135651 : ordinaryPi (FullData.A.row (135651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129209) := ⟨Elkies28.K28R060.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135651 : Fin 149155) 129209
    Elkies28.K28R060.datum096.translatedRoot Elkies28.K28R060.datum097.translatedRoot Elkies28.K28R060.datum098.translatedRoot
    Elkies28.K28R060.datum096.exponent Elkies28.K28R060.datum097.exponent Elkies28.K28R060.datum098.exponent
    Elkies28.K28R060.datum096.root Elkies28.K28R060.datum097.root Elkies28.K28R060.datum098.root
    12113 12114 12115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum096 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum096 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum097 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum097 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum098 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum098 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135651) =
      [(12113, 2), (12114, 2), (12115, 2)])

/-- Fully split scalar CSR row 135652, above 129223. -/
theorem row_135652 : ordinaryPi (FullData.A.row (135652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129223) := ⟨Elkies28.K28R060.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135652 : Fin 149155) 129223
    Elkies28.K28R060.datum100.translatedRoot Elkies28.K28R060.datum101.translatedRoot Elkies28.K28R060.datum102.translatedRoot
    Elkies28.K28R060.datum100.exponent Elkies28.K28R060.datum101.exponent Elkies28.K28R060.datum102.exponent
    Elkies28.K28R060.datum100.root Elkies28.K28R060.datum101.root Elkies28.K28R060.datum102.root
    12117 12118 12119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum100 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum100 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum101 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum101 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum102 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum102 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135652) =
      [(12117, 2), (12118, 2), (12119, 2)])

/-- Fully split scalar CSR row 135653, above 129229. -/
theorem row_135653 : ordinaryPi (FullData.A.row (135653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129229) := ⟨Elkies28.K28R060.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135653 : Fin 149155) 129229
    Elkies28.K28R060.datum103.translatedRoot Elkies28.K28R060.datum104.translatedRoot Elkies28.K28R060.datum105.translatedRoot
    Elkies28.K28R060.datum103.exponent Elkies28.K28R060.datum104.exponent Elkies28.K28R060.datum105.exponent
    Elkies28.K28R060.datum103.root Elkies28.K28R060.datum104.root Elkies28.K28R060.datum105.root
    12120 12121 12122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum103 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum103 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum104 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum104 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum105 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum105 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135653) =
      [(12120, 2), (12121, 2), (12122, 2)])

/-- Fully split scalar CSR row 135654, above 129277. -/
theorem row_135654 : ordinaryPi (FullData.A.row (135654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129277) := ⟨Elkies28.K28R060.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135654 : Fin 149155) 129277
    Elkies28.K28R060.datum107.translatedRoot Elkies28.K28R060.datum108.translatedRoot Elkies28.K28R060.datum109.translatedRoot
    Elkies28.K28R060.datum107.exponent Elkies28.K28R060.datum108.exponent Elkies28.K28R060.datum109.exponent
    Elkies28.K28R060.datum107.root Elkies28.K28R060.datum108.root Elkies28.K28R060.datum109.root
    12124 12125 12126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum107 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum107 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum108 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum108 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum109 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum109 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135654) =
      [(12124, 2), (12125, 2), (12126, 2)])

/-- Fully split scalar CSR row 135655, above 129293. -/
theorem row_135655 : ordinaryPi (FullData.A.row (135655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129293) := ⟨Elkies28.K28R060.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135655 : Fin 149155) 129293
    Elkies28.K28R060.datum112.translatedRoot Elkies28.K28R060.datum113.translatedRoot Elkies28.K28R060.datum114.translatedRoot
    Elkies28.K28R060.datum112.exponent Elkies28.K28R060.datum113.exponent Elkies28.K28R060.datum114.exponent
    Elkies28.K28R060.datum112.root Elkies28.K28R060.datum113.root Elkies28.K28R060.datum114.root
    12129 12130 12131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum112 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum112 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum113 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum113 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum114 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum114 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135655) =
      [(12129, 2), (12130, 2), (12131, 2)])

/-- Fully split scalar CSR row 135656, above 129439. -/
theorem row_135656 : ordinaryPi (FullData.A.row (135656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129439) := ⟨Elkies28.K28R060.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135656 : Fin 149155) 129439
    Elkies28.K28R060.datum121.translatedRoot Elkies28.K28R060.datum122.translatedRoot Elkies28.K28R060.datum123.translatedRoot
    Elkies28.K28R060.datum121.exponent Elkies28.K28R060.datum122.exponent Elkies28.K28R060.datum123.exponent
    Elkies28.K28R060.datum121.root Elkies28.K28R060.datum122.root Elkies28.K28R060.datum123.root
    12138 12139 12140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum121 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum121 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum122 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum122 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum123 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum123 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135656) =
      [(12138, 2), (12139, 2), (12140, 2)])

/-- Fully split scalar CSR row 135657, above 129469. -/
theorem row_135657 : ordinaryPi (FullData.A.row (135657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129469) := ⟨Elkies28.K28R060.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135657 : Fin 149155) 129469
    Elkies28.K28R060.datum126.translatedRoot Elkies28.K28R060.datum127.translatedRoot Elkies28.K28R060.datum128.translatedRoot
    Elkies28.K28R060.datum126.exponent Elkies28.K28R060.datum127.exponent Elkies28.K28R060.datum128.exponent
    Elkies28.K28R060.datum126.root Elkies28.K28R060.datum127.root Elkies28.K28R060.datum128.root
    12143 12144 12145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum126 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum126 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum127 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum127 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum128 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum128 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135657) =
      [(12143, 2), (12144, 2), (12145, 2)])

/-- Fully split scalar CSR row 135658, above 129553. -/
theorem row_135658 : ordinaryPi (FullData.A.row (135658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129553) := ⟨Elkies28.K28R060.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135658 : Fin 149155) 129553
    Elkies28.K28R060.datum136.translatedRoot Elkies28.K28R060.datum137.translatedRoot Elkies28.K28R060.datum138.translatedRoot
    Elkies28.K28R060.datum136.exponent Elkies28.K28R060.datum137.exponent Elkies28.K28R060.datum138.exponent
    Elkies28.K28R060.datum136.root Elkies28.K28R060.datum137.root Elkies28.K28R060.datum138.root
    12153 12154 12155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum136 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum136 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum137 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum137 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum138 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum138 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135658) =
      [(12153, 2), (12154, 2), (12155, 2)])

/-- Fully split scalar CSR row 135659, above 129593. -/
theorem row_135659 : ordinaryPi (FullData.A.row (135659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129593) := ⟨Elkies28.K28R060.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135659 : Fin 149155) 129593
    Elkies28.K28R060.datum142.translatedRoot Elkies28.K28R060.datum143.translatedRoot Elkies28.K28R060.datum144.translatedRoot
    Elkies28.K28R060.datum142.exponent Elkies28.K28R060.datum143.exponent Elkies28.K28R060.datum144.exponent
    Elkies28.K28R060.datum142.root Elkies28.K28R060.datum143.root Elkies28.K28R060.datum144.root
    12159 12160 12161
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum142 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum142 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum143 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum143 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum144 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum144 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12161, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135659) =
      [(12159, 2), (12160, 2), (12161, 2)])

/-- Fully split scalar CSR row 135660, above 129629. -/
theorem row_135660 : ordinaryPi (FullData.A.row (135660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129629) := ⟨Elkies28.K28R060.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135660 : Fin 149155) 129629
    Elkies28.K28R060.datum146.translatedRoot Elkies28.K28R060.datum147.translatedRoot Elkies28.K28R060.datum148.translatedRoot
    Elkies28.K28R060.datum146.exponent Elkies28.K28R060.datum147.exponent Elkies28.K28R060.datum148.exponent
    Elkies28.K28R060.datum146.root Elkies28.K28R060.datum147.root Elkies28.K28R060.datum148.root
    12163 12164 12165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum146 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum146 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum147 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum147 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum148 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum148 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135660) =
      [(12163, 2), (12164, 2), (12165, 2)])

/-- Fully split scalar CSR row 135661, above 129671. -/
theorem row_135661 : ordinaryPi (FullData.A.row (135661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129671) := ⟨Elkies28.K28R060.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135661 : Fin 149155) 129671
    Elkies28.K28R060.datum151.translatedRoot Elkies28.K28R060.datum152.translatedRoot Elkies28.K28R060.datum153.translatedRoot
    Elkies28.K28R060.datum151.exponent Elkies28.K28R060.datum152.exponent Elkies28.K28R060.datum153.exponent
    Elkies28.K28R060.datum151.root Elkies28.K28R060.datum152.root Elkies28.K28R060.datum153.root
    12168 12169 12170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum151 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum151 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum152 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum152 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum153 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum153 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135661) =
      [(12168, 2), (12169, 2), (12170, 2)])

/-- Fully split scalar CSR row 135662, above 129793. -/
theorem row_135662 : ordinaryPi (FullData.A.row (135662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 129793) := ⟨Elkies28.K28R060.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135662 : Fin 149155) 129793
    Elkies28.K28R060.datum158.translatedRoot Elkies28.K28R060.datum159.translatedRoot Elkies28.K28R060.datum160.translatedRoot
    Elkies28.K28R060.datum158.exponent Elkies28.K28R060.datum159.exponent Elkies28.K28R060.datum160.exponent
    Elkies28.K28R060.datum158.root Elkies28.K28R060.datum159.root Elkies28.K28R060.datum160.root
    12175 12176 12177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum158 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum158 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum159 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum159 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum160 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum160 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135662) =
      [(12175, 2), (12176, 2), (12177, 2)])

/-- Fully split scalar CSR row 135663, above 130003. -/
theorem row_135663 : ordinaryPi (FullData.A.row (135663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 130003) := ⟨Elkies28.K28R060.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135663 : Fin 149155) 130003
    Elkies28.K28R060.datum168.translatedRoot Elkies28.K28R060.datum169.translatedRoot Elkies28.K28R060.datum170.translatedRoot
    Elkies28.K28R060.datum168.exponent Elkies28.K28R060.datum169.exponent Elkies28.K28R060.datum170.exponent
    Elkies28.K28R060.datum168.root Elkies28.K28R060.datum169.root Elkies28.K28R060.datum170.root
    12185 12186 12187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum168 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum168 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum169 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum169 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum170 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum170 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135663) =
      [(12185, 2), (12186, 2), (12187, 2)])

/-- Fully split scalar CSR row 135664, above 130099. -/
theorem row_135664 : ordinaryPi (FullData.A.row (135664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 130099) := ⟨Elkies28.K28R060.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135664 : Fin 149155) 130099
    Elkies28.K28R060.datum178.translatedRoot Elkies28.K28R060.datum179.translatedRoot Elkies28.K28R060.datum180.translatedRoot
    Elkies28.K28R060.datum178.exponent Elkies28.K28R060.datum179.exponent Elkies28.K28R060.datum180.exponent
    Elkies28.K28R060.datum178.root Elkies28.K28R060.datum179.root Elkies28.K28R060.datum180.root
    12195 12196 12197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum178 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum178 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum179 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum179 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum180 ∈ Elkies28.K28C060.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum180 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135664) =
      [(12195, 2), (12196, 2), (12197, 2)])

/-- Fully split scalar CSR row 135665, above 130171. -/
theorem row_135665 : ordinaryPi (FullData.A.row (135665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 130171) := ⟨Elkies28.K28R060.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135665 : Fin 149155) 130171
    Elkies28.K28R060.datum183.translatedRoot Elkies28.K28R060.datum184.translatedRoot Elkies28.K28R060.datum185.translatedRoot
    Elkies28.K28R060.datum183.exponent Elkies28.K28R060.datum184.exponent Elkies28.K28R060.datum185.exponent
    Elkies28.K28R060.datum183.root Elkies28.K28R060.datum184.root Elkies28.K28R060.datum185.root
    12200 12201 12202
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum183 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum183 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum184 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum184 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum185 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum185 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12202, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135665) =
      [(12200, 2), (12201, 2), (12202, 2)])

/-- Fully split scalar CSR row 135666, above 130379. -/
theorem row_135666 : ordinaryPi (FullData.A.row (135666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 130379) := ⟨Elkies28.K28R060.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135666 : Fin 149155) 130379
    Elkies28.K28R060.datum199.translatedRoot Elkies28.K28R061.datum000.translatedRoot Elkies28.K28R061.datum001.translatedRoot
    Elkies28.K28R060.datum199.exponent Elkies28.K28R061.datum000.exponent Elkies28.K28R061.datum001.exponent
    Elkies28.K28R060.datum199.root Elkies28.K28R061.datum000.root Elkies28.K28R061.datum001.root
    12216 12217 12218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum199 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum199 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R060.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R060.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum000 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum000 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum001 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum001 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135666) =
      [(12216, 2), (12217, 2), (12218, 2)])

/-- Fully split scalar CSR row 135667, above 130409. -/
theorem row_135667 : ordinaryPi (FullData.A.row (135667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 130409) := ⟨Elkies28.K28R061.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135667 : Fin 149155) 130409
    Elkies28.K28R061.datum003.translatedRoot Elkies28.K28R061.datum004.translatedRoot Elkies28.K28R061.datum005.translatedRoot
    Elkies28.K28R061.datum003.exponent Elkies28.K28R061.datum004.exponent Elkies28.K28R061.datum005.exponent
    Elkies28.K28R061.datum003.root Elkies28.K28R061.datum004.root Elkies28.K28R061.datum005.root
    12220 12221 12222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum003 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum003 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum004 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum004 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum005 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum005 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135667) =
      [(12220, 2), (12221, 2), (12222, 2)])

/-- Fully split scalar CSR row 135668, above 130423. -/
theorem row_135668 : ordinaryPi (FullData.A.row (135668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 130423) := ⟨Elkies28.K28R061.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135668 : Fin 149155) 130423
    Elkies28.K28R061.datum007.translatedRoot Elkies28.K28R061.datum008.translatedRoot Elkies28.K28R061.datum009.translatedRoot
    Elkies28.K28R061.datum007.exponent Elkies28.K28R061.datum008.exponent Elkies28.K28R061.datum009.exponent
    Elkies28.K28R061.datum007.root Elkies28.K28R061.datum008.root Elkies28.K28R061.datum009.root
    12224 12225 12226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum007 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum007 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum008 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum008 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum009 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum009 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135668) =
      [(12224, 2), (12225, 2), (12226, 2)])

/-- Fully split scalar CSR row 135669, above 130553. -/
theorem row_135669 : ordinaryPi (FullData.A.row (135669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 130553) := ⟨Elkies28.K28R061.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135669 : Fin 149155) 130553
    Elkies28.K28R061.datum016.translatedRoot Elkies28.K28R061.datum017.translatedRoot Elkies28.K28R061.datum018.translatedRoot
    Elkies28.K28R061.datum016.exponent Elkies28.K28R061.datum017.exponent Elkies28.K28R061.datum018.exponent
    Elkies28.K28R061.datum016.root Elkies28.K28R061.datum017.root Elkies28.K28R061.datum018.root
    12233 12234 12235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum016 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum016 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum017 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum017 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum018 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum018 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135669) =
      [(12233, 2), (12234, 2), (12235, 2)])

/-- Fully split scalar CSR row 135670, above 130693. -/
theorem row_135670 : ordinaryPi (FullData.A.row (135670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 130693) := ⟨Elkies28.K28R061.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135670 : Fin 149155) 130693
    Elkies28.K28R061.datum029.translatedRoot Elkies28.K28R061.datum030.translatedRoot Elkies28.K28R061.datum031.translatedRoot
    Elkies28.K28R061.datum029.exponent Elkies28.K28R061.datum030.exponent Elkies28.K28R061.datum031.exponent
    Elkies28.K28R061.datum029.root Elkies28.K28R061.datum030.root Elkies28.K28R061.datum031.root
    12246 12247 12248
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum029 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum029 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum030 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum030 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum031 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum031 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12248, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135670) =
      [(12246, 2), (12247, 2), (12248, 2)])

/-- Fully split scalar CSR row 135671, above 130843. -/
theorem row_135671 : ordinaryPi (FullData.A.row (135671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 130843) := ⟨Elkies28.K28R061.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135671 : Fin 149155) 130843
    Elkies28.K28R061.datum041.translatedRoot Elkies28.K28R061.datum042.translatedRoot Elkies28.K28R061.datum043.translatedRoot
    Elkies28.K28R061.datum041.exponent Elkies28.K28R061.datum042.exponent Elkies28.K28R061.datum043.exponent
    Elkies28.K28R061.datum041.root Elkies28.K28R061.datum042.root Elkies28.K28R061.datum043.root
    12258 12259 12260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum041 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum041 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum042 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum042 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum043 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum043 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135671) =
      [(12258, 2), (12259, 2), (12260, 2)])

/-- Fully split scalar CSR row 135672, above 130981. -/
theorem row_135672 : ordinaryPi (FullData.A.row (135672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 130981) := ⟨Elkies28.K28R061.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135672 : Fin 149155) 130981
    Elkies28.K28R061.datum046.translatedRoot Elkies28.K28R061.datum047.translatedRoot Elkies28.K28R061.datum048.translatedRoot
    Elkies28.K28R061.datum046.exponent Elkies28.K28R061.datum047.exponent Elkies28.K28R061.datum048.exponent
    Elkies28.K28R061.datum046.root Elkies28.K28R061.datum047.root Elkies28.K28R061.datum048.root
    12263 12264 12265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum046 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum046 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum047 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum047 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum048 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum048 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135672) =
      [(12263, 2), (12264, 2), (12265, 2)])

/-- Fully split scalar CSR row 135673, above 131063. -/
theorem row_135673 : ordinaryPi (FullData.A.row (135673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131063) := ⟨Elkies28.K28R061.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135673 : Fin 149155) 131063
    Elkies28.K28R061.datum054.translatedRoot Elkies28.K28R061.datum055.translatedRoot Elkies28.K28R061.datum056.translatedRoot
    Elkies28.K28R061.datum054.exponent Elkies28.K28R061.datum055.exponent Elkies28.K28R061.datum056.exponent
    Elkies28.K28R061.datum054.root Elkies28.K28R061.datum055.root Elkies28.K28R061.datum056.root
    12271 12272 12273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum054 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum054 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum055 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum055 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum056 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum056 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135673) =
      [(12271, 2), (12272, 2), (12273, 2)])

/-- Fully split scalar CSR row 135674, above 131249. -/
theorem row_135674 : ordinaryPi (FullData.A.row (135674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131249) := ⟨Elkies28.K28R061.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135674 : Fin 149155) 131249
    Elkies28.K28R061.datum066.translatedRoot Elkies28.K28R061.datum067.translatedRoot Elkies28.K28R061.datum068.translatedRoot
    Elkies28.K28R061.datum066.exponent Elkies28.K28R061.datum067.exponent Elkies28.K28R061.datum068.exponent
    Elkies28.K28R061.datum066.root Elkies28.K28R061.datum067.root Elkies28.K28R061.datum068.root
    12283 12284 12285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum066 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum066 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum067 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum067 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum068 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum068 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135674) =
      [(12283, 2), (12284, 2), (12285, 2)])

/-- Fully split scalar CSR row 135675, above 131303. -/
theorem row_135675 : ordinaryPi (FullData.A.row (135675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131303) := ⟨Elkies28.K28R061.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135675 : Fin 149155) 131303
    Elkies28.K28R061.datum072.translatedRoot Elkies28.K28R061.datum073.translatedRoot Elkies28.K28R061.datum074.translatedRoot
    Elkies28.K28R061.datum072.exponent Elkies28.K28R061.datum073.exponent Elkies28.K28R061.datum074.exponent
    Elkies28.K28R061.datum072.root Elkies28.K28R061.datum073.root Elkies28.K28R061.datum074.root
    12289 12290 12291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum072 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum072 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum073 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum073 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum074 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum074 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135675) =
      [(12289, 2), (12290, 2), (12291, 2)])

/-- Fully split scalar CSR row 135676, above 131431. -/
theorem row_135676 : ordinaryPi (FullData.A.row (135676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131431) := ⟨Elkies28.K28R061.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135676 : Fin 149155) 131431
    Elkies28.K28R061.datum081.translatedRoot Elkies28.K28R061.datum082.translatedRoot Elkies28.K28R061.datum083.translatedRoot
    Elkies28.K28R061.datum081.exponent Elkies28.K28R061.datum082.exponent Elkies28.K28R061.datum083.exponent
    Elkies28.K28R061.datum081.root Elkies28.K28R061.datum082.root Elkies28.K28R061.datum083.root
    12298 12299 12300
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum081 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum081 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum082 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum082 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum083 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum083 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12300, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135676) =
      [(12298, 2), (12299, 2), (12300, 2)])

/-- Fully split scalar CSR row 135677, above 131759. -/
theorem row_135677 : ordinaryPi (FullData.A.row (135677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131759) := ⟨Elkies28.K28R061.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135677 : Fin 149155) 131759
    Elkies28.K28R061.datum102.translatedRoot Elkies28.K28R061.datum103.translatedRoot Elkies28.K28R061.datum104.translatedRoot
    Elkies28.K28R061.datum102.exponent Elkies28.K28R061.datum103.exponent Elkies28.K28R061.datum104.exponent
    Elkies28.K28R061.datum102.root Elkies28.K28R061.datum103.root Elkies28.K28R061.datum104.root
    12319 12320 12321
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum102 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum102 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum103 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum103 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum104 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum104 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12321, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135677) =
      [(12319, 2), (12320, 2), (12321, 2)])

/-- Fully split scalar CSR row 135678, above 131771. -/
theorem row_135678 : ordinaryPi (FullData.A.row (135678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131771) := ⟨Elkies28.K28R061.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135678 : Fin 149155) 131771
    Elkies28.K28R061.datum105.translatedRoot Elkies28.K28R061.datum106.translatedRoot Elkies28.K28R061.datum107.translatedRoot
    Elkies28.K28R061.datum105.exponent Elkies28.K28R061.datum106.exponent Elkies28.K28R061.datum107.exponent
    Elkies28.K28R061.datum105.root Elkies28.K28R061.datum106.root Elkies28.K28R061.datum107.root
    12322 12323 12324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum105 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum105 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum106 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum106 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum107 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum107 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135678) =
      [(12322, 2), (12323, 2), (12324, 2)])

/-- Fully split scalar CSR row 135679, above 131837. -/
theorem row_135679 : ordinaryPi (FullData.A.row (135679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131837) := ⟨Elkies28.K28R061.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135679 : Fin 149155) 131837
    Elkies28.K28R061.datum112.translatedRoot Elkies28.K28R061.datum113.translatedRoot Elkies28.K28R061.datum114.translatedRoot
    Elkies28.K28R061.datum112.exponent Elkies28.K28R061.datum113.exponent Elkies28.K28R061.datum114.exponent
    Elkies28.K28R061.datum112.root Elkies28.K28R061.datum113.root Elkies28.K28R061.datum114.root
    12329 12330 12331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum112 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum112 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum113 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum113 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum114 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum114 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135679) =
      [(12329, 2), (12330, 2), (12331, 2)])

/-- Fully split scalar CSR row 135680, above 131899. -/
theorem row_135680 : ordinaryPi (FullData.A.row (135680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131899) := ⟨Elkies28.K28R061.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135680 : Fin 149155) 131899
    Elkies28.K28R061.datum119.translatedRoot Elkies28.K28R061.datum120.translatedRoot Elkies28.K28R061.datum121.translatedRoot
    Elkies28.K28R061.datum119.exponent Elkies28.K28R061.datum120.exponent Elkies28.K28R061.datum121.exponent
    Elkies28.K28R061.datum119.root Elkies28.K28R061.datum120.root Elkies28.K28R061.datum121.root
    12336 12337 12338
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum119 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum119 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum120 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum120 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum121 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum121 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12338, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135680) =
      [(12336, 2), (12337, 2), (12338, 2)])

/-- Fully split scalar CSR row 135681, above 131933. -/
theorem row_135681 : ordinaryPi (FullData.A.row (135681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131933) := ⟨Elkies28.K28R061.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135681 : Fin 149155) 131933
    Elkies28.K28R061.datum123.translatedRoot Elkies28.K28R061.datum124.translatedRoot Elkies28.K28R061.datum125.translatedRoot
    Elkies28.K28R061.datum123.exponent Elkies28.K28R061.datum124.exponent Elkies28.K28R061.datum125.exponent
    Elkies28.K28R061.datum123.root Elkies28.K28R061.datum124.root Elkies28.K28R061.datum125.root
    12340 12341 12342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum123 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum123 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum124 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum124 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum125 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum125 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135681) =
      [(12340, 2), (12341, 2), (12342, 2)])

/-- Fully split scalar CSR row 135682, above 131939. -/
theorem row_135682 : ordinaryPi (FullData.A.row (135682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131939) := ⟨Elkies28.K28R061.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135682 : Fin 149155) 131939
    Elkies28.K28R061.datum126.translatedRoot Elkies28.K28R061.datum127.translatedRoot Elkies28.K28R061.datum128.translatedRoot
    Elkies28.K28R061.datum126.exponent Elkies28.K28R061.datum127.exponent Elkies28.K28R061.datum128.exponent
    Elkies28.K28R061.datum126.root Elkies28.K28R061.datum127.root Elkies28.K28R061.datum128.root
    12343 12344 12345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum126 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum126 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum127 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum127 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum128 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum128 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135682) =
      [(12343, 2), (12344, 2), (12345, 2)])

/-- Fully split scalar CSR row 135683, above 131941. -/
theorem row_135683 : ordinaryPi (FullData.A.row (135683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 131941) := ⟨Elkies28.K28R061.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135683 : Fin 149155) 131941
    Elkies28.K28R061.datum129.translatedRoot Elkies28.K28R061.datum130.translatedRoot Elkies28.K28R061.datum131.translatedRoot
    Elkies28.K28R061.datum129.exponent Elkies28.K28R061.datum130.exponent Elkies28.K28R061.datum131.exponent
    Elkies28.K28R061.datum129.root Elkies28.K28R061.datum130.root Elkies28.K28R061.datum131.root
    12346 12347 12348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum129 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum129 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum130 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum130 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum131 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum131 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135683) =
      [(12346, 2), (12347, 2), (12348, 2)])

/-- Fully split scalar CSR row 135684, above 132071. -/
theorem row_135684 : ordinaryPi (FullData.A.row (135684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 132071) := ⟨Elkies28.K28R061.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135684 : Fin 149155) 132071
    Elkies28.K28R061.datum137.translatedRoot Elkies28.K28R061.datum138.translatedRoot Elkies28.K28R061.datum139.translatedRoot
    Elkies28.K28R061.datum137.exponent Elkies28.K28R061.datum138.exponent Elkies28.K28R061.datum139.exponent
    Elkies28.K28R061.datum137.root Elkies28.K28R061.datum138.root Elkies28.K28R061.datum139.root
    12354 12355 12356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum137 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum137 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum138 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum138 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum139 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum139 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135684) =
      [(12354, 2), (12355, 2), (12356, 2)])

/-- Fully split scalar CSR row 135685, above 132263. -/
theorem row_135685 : ordinaryPi (FullData.A.row (135685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 132263) := ⟨Elkies28.K28R061.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135685 : Fin 149155) 132263
    Elkies28.K28R061.datum151.translatedRoot Elkies28.K28R061.datum152.translatedRoot Elkies28.K28R061.datum153.translatedRoot
    Elkies28.K28R061.datum151.exponent Elkies28.K28R061.datum152.exponent Elkies28.K28R061.datum153.exponent
    Elkies28.K28R061.datum151.root Elkies28.K28R061.datum152.root Elkies28.K28R061.datum153.root
    12368 12369 12370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum151 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum151 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum152 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum152 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum153 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum153 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135685) =
      [(12368, 2), (12369, 2), (12370, 2)])

/-- Fully split scalar CSR row 135686, above 132329. -/
theorem row_135686 : ordinaryPi (FullData.A.row (135686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 132329) := ⟨Elkies28.K28R061.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135686 : Fin 149155) 132329
    Elkies28.K28R061.datum155.translatedRoot Elkies28.K28R061.datum156.translatedRoot Elkies28.K28R061.datum157.translatedRoot
    Elkies28.K28R061.datum155.exponent Elkies28.K28R061.datum156.exponent Elkies28.K28R061.datum157.exponent
    Elkies28.K28R061.datum155.root Elkies28.K28R061.datum156.root Elkies28.K28R061.datum157.root
    12372 12373 12374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum155 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum155 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum156 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum156 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum157 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum157 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135686) =
      [(12372, 2), (12373, 2), (12374, 2)])

/-- Fully split scalar CSR row 135687, above 132499. -/
theorem row_135687 : ordinaryPi (FullData.A.row (135687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 132499) := ⟨Elkies28.K28R061.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135687 : Fin 149155) 132499
    Elkies28.K28R061.datum166.translatedRoot Elkies28.K28R061.datum167.translatedRoot Elkies28.K28R061.datum168.translatedRoot
    Elkies28.K28R061.datum166.exponent Elkies28.K28R061.datum167.exponent Elkies28.K28R061.datum168.exponent
    Elkies28.K28R061.datum166.root Elkies28.K28R061.datum167.root Elkies28.K28R061.datum168.root
    12383 12384 12385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum166 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum166 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum167 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum167 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum168 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum168 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135687) =
      [(12383, 2), (12384, 2), (12385, 2)])

/-- Fully split scalar CSR row 135688, above 132511. -/
theorem row_135688 : ordinaryPi (FullData.A.row (135688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 132511) := ⟨Elkies28.K28R061.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135688 : Fin 149155) 132511
    Elkies28.K28R061.datum169.translatedRoot Elkies28.K28R061.datum170.translatedRoot Elkies28.K28R061.datum171.translatedRoot
    Elkies28.K28R061.datum169.exponent Elkies28.K28R061.datum170.exponent Elkies28.K28R061.datum171.exponent
    Elkies28.K28R061.datum169.root Elkies28.K28R061.datum170.root Elkies28.K28R061.datum171.root
    12386 12387 12388
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum169 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum169 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum170 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum170 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum171 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum171 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12388, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135688) =
      [(12386, 2), (12387, 2), (12388, 2)])

/-- Fully split scalar CSR row 135689, above 132529. -/
theorem row_135689 : ordinaryPi (FullData.A.row (135689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 132529) := ⟨Elkies28.K28R061.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135689 : Fin 149155) 132529
    Elkies28.K28R061.datum173.translatedRoot Elkies28.K28R061.datum174.translatedRoot Elkies28.K28R061.datum175.translatedRoot
    Elkies28.K28R061.datum173.exponent Elkies28.K28R061.datum174.exponent Elkies28.K28R061.datum175.exponent
    Elkies28.K28R061.datum173.root Elkies28.K28R061.datum174.root Elkies28.K28R061.datum175.root
    12390 12391 12392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum173 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum173 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum174 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum174 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum175 ∈ Elkies28.K28C061.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum175 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135689) =
      [(12390, 2), (12391, 2), (12392, 2)])

/-- Fully split scalar CSR row 135690, above 132707. -/
theorem row_135690 : ordinaryPi (FullData.A.row (135690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 132707) := ⟨Elkies28.K28R061.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135690 : Fin 149155) 132707
    Elkies28.K28R061.datum185.translatedRoot Elkies28.K28R061.datum186.translatedRoot Elkies28.K28R061.datum187.translatedRoot
    Elkies28.K28R061.datum185.exponent Elkies28.K28R061.datum186.exponent Elkies28.K28R061.datum187.exponent
    Elkies28.K28R061.datum185.root Elkies28.K28R061.datum186.root Elkies28.K28R061.datum187.root
    12402 12403 12404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum185 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum185 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum186 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum186 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum187 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum187 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135690) =
      [(12402, 2), (12403, 2), (12404, 2)])

/-- Fully split scalar CSR row 135691, above 132761. -/
theorem row_135691 : ordinaryPi (FullData.A.row (135691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 132761) := ⟨Elkies28.K28R061.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135691 : Fin 149155) 132761
    Elkies28.K28R061.datum193.translatedRoot Elkies28.K28R061.datum194.translatedRoot Elkies28.K28R061.datum195.translatedRoot
    Elkies28.K28R061.datum193.exponent Elkies28.K28R061.datum194.exponent Elkies28.K28R061.datum195.exponent
    Elkies28.K28R061.datum193.root Elkies28.K28R061.datum194.root Elkies28.K28R061.datum195.root
    12410 12411 12412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum193 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum193 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum194 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum194 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum195 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum195 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135691) =
      [(12410, 2), (12411, 2), (12412, 2)])

/-- Fully split scalar CSR row 135692, above 132887. -/
theorem row_135692 : ordinaryPi (FullData.A.row (135692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 132887) := ⟨Elkies28.K28R062.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135692 : Fin 149155) 132887
    Elkies28.K28R062.datum001.translatedRoot Elkies28.K28R062.datum002.translatedRoot Elkies28.K28R062.datum003.translatedRoot
    Elkies28.K28R062.datum001.exponent Elkies28.K28R062.datum002.exponent Elkies28.K28R062.datum003.exponent
    Elkies28.K28R062.datum001.root Elkies28.K28R062.datum002.root Elkies28.K28R062.datum003.root
    12418 12419 12420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum001 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum001 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum002 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum002 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum003 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum003 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135692) =
      [(12418, 2), (12419, 2), (12420, 2)])

/-- Fully split scalar CSR row 135693, above 132947. -/
theorem row_135693 : ordinaryPi (FullData.A.row (135693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 132947) := ⟨Elkies28.K28R062.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135693 : Fin 149155) 132947
    Elkies28.K28R062.datum005.translatedRoot Elkies28.K28R062.datum006.translatedRoot Elkies28.K28R062.datum007.translatedRoot
    Elkies28.K28R062.datum005.exponent Elkies28.K28R062.datum006.exponent Elkies28.K28R062.datum007.exponent
    Elkies28.K28R062.datum005.root Elkies28.K28R062.datum006.root Elkies28.K28R062.datum007.root
    12422 12423 12424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum005 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum005 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum006 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum006 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum007 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum007 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135693) =
      [(12422, 2), (12423, 2), (12424, 2)])

/-- Fully split scalar CSR row 135694, above 132971. -/
theorem row_135694 : ordinaryPi (FullData.A.row (135694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 132971) := ⟨Elkies28.K28R062.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135694 : Fin 149155) 132971
    Elkies28.K28R062.datum011.translatedRoot Elkies28.K28R062.datum012.translatedRoot Elkies28.K28R062.datum013.translatedRoot
    Elkies28.K28R062.datum011.exponent Elkies28.K28R062.datum012.exponent Elkies28.K28R062.datum013.exponent
    Elkies28.K28R062.datum011.root Elkies28.K28R062.datum012.root Elkies28.K28R062.datum013.root
    12428 12429 12430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum011 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum011 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum012 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum012 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum013 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum013 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135694) =
      [(12428, 2), (12429, 2), (12430, 2)])

/-- Fully split scalar CSR row 135695, above 133033. -/
theorem row_135695 : ordinaryPi (FullData.A.row (135695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 133033) := ⟨Elkies28.K28R062.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135695 : Fin 149155) 133033
    Elkies28.K28R062.datum014.translatedRoot Elkies28.K28R062.datum015.translatedRoot Elkies28.K28R062.datum016.translatedRoot
    Elkies28.K28R062.datum014.exponent Elkies28.K28R062.datum015.exponent Elkies28.K28R062.datum016.exponent
    Elkies28.K28R062.datum014.root Elkies28.K28R062.datum015.root Elkies28.K28R062.datum016.root
    12431 12432 12433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum014 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum014 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum015 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum015 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum016 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum016 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135695) =
      [(12431, 2), (12432, 2), (12433, 2)])

/-- Fully split scalar CSR row 135696, above 133493. -/
theorem row_135696 : ordinaryPi (FullData.A.row (135696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 133493) := ⟨Elkies28.K28R062.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135696 : Fin 149155) 133493
    Elkies28.K28R062.datum042.translatedRoot Elkies28.K28R062.datum043.translatedRoot Elkies28.K28R062.datum044.translatedRoot
    Elkies28.K28R062.datum042.exponent Elkies28.K28R062.datum043.exponent Elkies28.K28R062.datum044.exponent
    Elkies28.K28R062.datum042.root Elkies28.K28R062.datum043.root Elkies28.K28R062.datum044.root
    12459 12460 12461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum042 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum042 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum043 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum043 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum044 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum044 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135696) =
      [(12459, 2), (12460, 2), (12461, 2)])

/-- Fully split scalar CSR row 135697, above 133541. -/
theorem row_135697 : ordinaryPi (FullData.A.row (135697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 133541) := ⟨Elkies28.K28R062.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135697 : Fin 149155) 133541
    Elkies28.K28R062.datum046.translatedRoot Elkies28.K28R062.datum047.translatedRoot Elkies28.K28R062.datum048.translatedRoot
    Elkies28.K28R062.datum046.exponent Elkies28.K28R062.datum047.exponent Elkies28.K28R062.datum048.exponent
    Elkies28.K28R062.datum046.root Elkies28.K28R062.datum047.root Elkies28.K28R062.datum048.root
    12463 12464 12465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum046 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum046 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum047 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum047 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum048 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum048 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135697) =
      [(12463, 2), (12464, 2), (12465, 2)])

/-- Fully split scalar CSR row 135698, above 133669. -/
theorem row_135698 : ordinaryPi (FullData.A.row (135698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 133669) := ⟨Elkies28.K28R062.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135698 : Fin 149155) 133669
    Elkies28.K28R062.datum055.translatedRoot Elkies28.K28R062.datum056.translatedRoot Elkies28.K28R062.datum057.translatedRoot
    Elkies28.K28R062.datum055.exponent Elkies28.K28R062.datum056.exponent Elkies28.K28R062.datum057.exponent
    Elkies28.K28R062.datum055.root Elkies28.K28R062.datum056.root Elkies28.K28R062.datum057.root
    12472 12473 12474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum055 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum055 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum056 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum056 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum057 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum057 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135698) =
      [(12472, 2), (12473, 2), (12474, 2)])

/-- Fully split scalar CSR row 135699, above 133733. -/
theorem row_135699 : ordinaryPi (FullData.A.row (135699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 133733) := ⟨Elkies28.K28R062.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135699 : Fin 149155) 133733
    Elkies28.K28R062.datum059.translatedRoot Elkies28.K28R062.datum060.translatedRoot Elkies28.K28R062.datum061.translatedRoot
    Elkies28.K28R062.datum059.exponent Elkies28.K28R062.datum060.exponent Elkies28.K28R062.datum061.exponent
    Elkies28.K28R062.datum059.root Elkies28.K28R062.datum060.root Elkies28.K28R062.datum061.root
    12476 12477 12478
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum059 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum059 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum060 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum060 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum061 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum061 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12478, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135699) =
      [(12476, 2), (12477, 2), (12478, 2)])

/-- Fully split scalar CSR row 135700, above 133801. -/
theorem row_135700 : ordinaryPi (FullData.A.row (135700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 133801) := ⟨Elkies28.K28R062.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135700 : Fin 149155) 133801
    Elkies28.K28R062.datum063.translatedRoot Elkies28.K28R062.datum064.translatedRoot Elkies28.K28R062.datum065.translatedRoot
    Elkies28.K28R062.datum063.exponent Elkies28.K28R062.datum064.exponent Elkies28.K28R062.datum065.exponent
    Elkies28.K28R062.datum063.root Elkies28.K28R062.datum064.root Elkies28.K28R062.datum065.root
    12480 12481 12482
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum063 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum063 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum064 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum064 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum065 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum065 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12482, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135700) =
      [(12480, 2), (12481, 2), (12482, 2)])

/-- Fully split scalar CSR row 135701, above 133843. -/
theorem row_135701 : ordinaryPi (FullData.A.row (135701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 133843) := ⟨Elkies28.K28R062.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135701 : Fin 149155) 133843
    Elkies28.K28R062.datum069.translatedRoot Elkies28.K28R062.datum070.translatedRoot Elkies28.K28R062.datum071.translatedRoot
    Elkies28.K28R062.datum069.exponent Elkies28.K28R062.datum070.exponent Elkies28.K28R062.datum071.exponent
    Elkies28.K28R062.datum069.root Elkies28.K28R062.datum070.root Elkies28.K28R062.datum071.root
    12486 12487 12488
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum069 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum069 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum070 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum070 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum071 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum071 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12488, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135701) =
      [(12486, 2), (12487, 2), (12488, 2)])

/-- Fully split scalar CSR row 135702, above 133853. -/
theorem row_135702 : ordinaryPi (FullData.A.row (135702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 133853) := ⟨Elkies28.K28R062.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135702 : Fin 149155) 133853
    Elkies28.K28R062.datum072.translatedRoot Elkies28.K28R062.datum073.translatedRoot Elkies28.K28R062.datum074.translatedRoot
    Elkies28.K28R062.datum072.exponent Elkies28.K28R062.datum073.exponent Elkies28.K28R062.datum074.exponent
    Elkies28.K28R062.datum072.root Elkies28.K28R062.datum073.root Elkies28.K28R062.datum074.root
    12489 12490 12491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum072 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum072 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum073 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum073 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum074 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum074 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135702) =
      [(12489, 2), (12490, 2), (12491, 2)])

/-- Fully split scalar CSR row 135703, above 133981. -/
theorem row_135703 : ordinaryPi (FullData.A.row (135703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 133981) := ⟨Elkies28.K28R062.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135703 : Fin 149155) 133981
    Elkies28.K28R062.datum080.translatedRoot Elkies28.K28R062.datum081.translatedRoot Elkies28.K28R062.datum082.translatedRoot
    Elkies28.K28R062.datum080.exponent Elkies28.K28R062.datum081.exponent Elkies28.K28R062.datum082.exponent
    Elkies28.K28R062.datum080.root Elkies28.K28R062.datum081.root Elkies28.K28R062.datum082.root
    12497 12498 12499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum080 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum080 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum081 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum081 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum082 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum082 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135703) =
      [(12497, 2), (12498, 2), (12499, 2)])

/-- Fully split scalar CSR row 135704, above 134053. -/
theorem row_135704 : ordinaryPi (FullData.A.row (135704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134053) := ⟨Elkies28.K28R062.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135704 : Fin 149155) 134053
    Elkies28.K28R062.datum086.translatedRoot Elkies28.K28R062.datum087.translatedRoot Elkies28.K28R062.datum088.translatedRoot
    Elkies28.K28R062.datum086.exponent Elkies28.K28R062.datum087.exponent Elkies28.K28R062.datum088.exponent
    Elkies28.K28R062.datum086.root Elkies28.K28R062.datum087.root Elkies28.K28R062.datum088.root
    12503 12504 12505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum086 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum086 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum087 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum087 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum088 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum088 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135704) =
      [(12503, 2), (12504, 2), (12505, 2)])

/-- Fully split scalar CSR row 135705, above 134059. -/
theorem row_135705 : ordinaryPi (FullData.A.row (135705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134059) := ⟨Elkies28.K28R062.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135705 : Fin 149155) 134059
    Elkies28.K28R062.datum089.translatedRoot Elkies28.K28R062.datum090.translatedRoot Elkies28.K28R062.datum091.translatedRoot
    Elkies28.K28R062.datum089.exponent Elkies28.K28R062.datum090.exponent Elkies28.K28R062.datum091.exponent
    Elkies28.K28R062.datum089.root Elkies28.K28R062.datum090.root Elkies28.K28R062.datum091.root
    12506 12507 12508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum089 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum089 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum090 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum090 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum091 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum091 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135705) =
      [(12506, 2), (12507, 2), (12508, 2)])

/-- Fully split scalar CSR row 135706, above 134243. -/
theorem row_135706 : ordinaryPi (FullData.A.row (135706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134243) := ⟨Elkies28.K28R062.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135706 : Fin 149155) 134243
    Elkies28.K28R062.datum102.translatedRoot Elkies28.K28R062.datum103.translatedRoot Elkies28.K28R062.datum104.translatedRoot
    Elkies28.K28R062.datum102.exponent Elkies28.K28R062.datum103.exponent Elkies28.K28R062.datum104.exponent
    Elkies28.K28R062.datum102.root Elkies28.K28R062.datum103.root Elkies28.K28R062.datum104.root
    12519 12520 12521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum102 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum102 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum103 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum103 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum104 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum104 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135706) =
      [(12519, 2), (12520, 2), (12521, 2)])

/-- Fully split scalar CSR row 135707, above 134263. -/
theorem row_135707 : ordinaryPi (FullData.A.row (135707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134263) := ⟨Elkies28.K28R062.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135707 : Fin 149155) 134263
    Elkies28.K28R062.datum106.translatedRoot Elkies28.K28R062.datum107.translatedRoot Elkies28.K28R062.datum108.translatedRoot
    Elkies28.K28R062.datum106.exponent Elkies28.K28R062.datum107.exponent Elkies28.K28R062.datum108.exponent
    Elkies28.K28R062.datum106.root Elkies28.K28R062.datum107.root Elkies28.K28R062.datum108.root
    12523 12524 12525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum106 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum106 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum107 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum107 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum108 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum108 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135707) =
      [(12523, 2), (12524, 2), (12525, 2)])

/-- Fully split scalar CSR row 135708, above 134359. -/
theorem row_135708 : ordinaryPi (FullData.A.row (135708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134359) := ⟨Elkies28.K28R062.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135708 : Fin 149155) 134359
    Elkies28.K28R062.datum116.translatedRoot Elkies28.K28R062.datum117.translatedRoot Elkies28.K28R062.datum118.translatedRoot
    Elkies28.K28R062.datum116.exponent Elkies28.K28R062.datum117.exponent Elkies28.K28R062.datum118.exponent
    Elkies28.K28R062.datum116.root Elkies28.K28R062.datum117.root Elkies28.K28R062.datum118.root
    12533 12534 12535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum116 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum116 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum117 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum117 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum118 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum118 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135708) =
      [(12533, 2), (12534, 2), (12535, 2)])

/-- Fully split scalar CSR row 135709, above 134399. -/
theorem row_135709 : ordinaryPi (FullData.A.row (135709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134399) := ⟨Elkies28.K28R062.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135709 : Fin 149155) 134399
    Elkies28.K28R062.datum121.translatedRoot Elkies28.K28R062.datum122.translatedRoot Elkies28.K28R062.datum123.translatedRoot
    Elkies28.K28R062.datum121.exponent Elkies28.K28R062.datum122.exponent Elkies28.K28R062.datum123.exponent
    Elkies28.K28R062.datum121.root Elkies28.K28R062.datum122.root Elkies28.K28R062.datum123.root
    12538 12539 12540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum121 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum121 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum122 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum122 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum123 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum123 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135709) =
      [(12538, 2), (12539, 2), (12540, 2)])

/-- Fully split scalar CSR row 135710, above 134417. -/
theorem row_135710 : ordinaryPi (FullData.A.row (135710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134417) := ⟨Elkies28.K28R062.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135710 : Fin 149155) 134417
    Elkies28.K28R062.datum125.translatedRoot Elkies28.K28R062.datum126.translatedRoot Elkies28.K28R062.datum127.translatedRoot
    Elkies28.K28R062.datum125.exponent Elkies28.K28R062.datum126.exponent Elkies28.K28R062.datum127.exponent
    Elkies28.K28R062.datum125.root Elkies28.K28R062.datum126.root Elkies28.K28R062.datum127.root
    12542 12543 12544
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum125 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum125 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum126 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum126 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum127 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum127 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12544, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135710) =
      [(12542, 2), (12543, 2), (12544, 2)])

/-- Fully split scalar CSR row 135711, above 134503. -/
theorem row_135711 : ordinaryPi (FullData.A.row (135711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134503) := ⟨Elkies28.K28R062.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135711 : Fin 149155) 134503
    Elkies28.K28R062.datum131.translatedRoot Elkies28.K28R062.datum132.translatedRoot Elkies28.K28R062.datum133.translatedRoot
    Elkies28.K28R062.datum131.exponent Elkies28.K28R062.datum132.exponent Elkies28.K28R062.datum133.exponent
    Elkies28.K28R062.datum131.root Elkies28.K28R062.datum132.root Elkies28.K28R062.datum133.root
    12548 12549 12550
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum131 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum131 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum132 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum132 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum133 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum133 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12550, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135711) =
      [(12548, 2), (12549, 2), (12550, 2)])

/-- Fully split scalar CSR row 135712, above 134513. -/
theorem row_135712 : ordinaryPi (FullData.A.row (135712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134513) := ⟨Elkies28.K28R062.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135712 : Fin 149155) 134513
    Elkies28.K28R062.datum134.translatedRoot Elkies28.K28R062.datum135.translatedRoot Elkies28.K28R062.datum136.translatedRoot
    Elkies28.K28R062.datum134.exponent Elkies28.K28R062.datum135.exponent Elkies28.K28R062.datum136.exponent
    Elkies28.K28R062.datum134.root Elkies28.K28R062.datum135.root Elkies28.K28R062.datum136.root
    12551 12552 12553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum134 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum134 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum135 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum135 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum136 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum136 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135712) =
      [(12551, 2), (12552, 2), (12553, 2)])

/-- Fully split scalar CSR row 135713, above 134581. -/
theorem row_135713 : ordinaryPi (FullData.A.row (135713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134581) := ⟨Elkies28.K28R062.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135713 : Fin 149155) 134581
    Elkies28.K28R062.datum137.translatedRoot Elkies28.K28R062.datum138.translatedRoot Elkies28.K28R062.datum139.translatedRoot
    Elkies28.K28R062.datum137.exponent Elkies28.K28R062.datum138.exponent Elkies28.K28R062.datum139.exponent
    Elkies28.K28R062.datum137.root Elkies28.K28R062.datum138.root Elkies28.K28R062.datum139.root
    12554 12555 12556
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum137 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum137 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum138 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum138 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum139 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum139 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12556, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135713) =
      [(12554, 2), (12555, 2), (12556, 2)])

/-- Fully split scalar CSR row 135714, above 134669. -/
theorem row_135714 : ordinaryPi (FullData.A.row (135714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134669) := ⟨Elkies28.K28R062.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135714 : Fin 149155) 134669
    Elkies28.K28R062.datum145.translatedRoot Elkies28.K28R062.datum146.translatedRoot Elkies28.K28R062.datum147.translatedRoot
    Elkies28.K28R062.datum145.exponent Elkies28.K28R062.datum146.exponent Elkies28.K28R062.datum147.exponent
    Elkies28.K28R062.datum145.root Elkies28.K28R062.datum146.root Elkies28.K28R062.datum147.root
    12562 12563 12564
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum145 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum145 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum146 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum146 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum147 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum147 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12564, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135714) =
      [(12562, 2), (12563, 2), (12564, 2)])

/-- Fully split scalar CSR row 135715, above 134839. -/
theorem row_135715 : ordinaryPi (FullData.A.row (135715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134839) := ⟨Elkies28.K28R062.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135715 : Fin 149155) 134839
    Elkies28.K28R062.datum152.translatedRoot Elkies28.K28R062.datum153.translatedRoot Elkies28.K28R062.datum154.translatedRoot
    Elkies28.K28R062.datum152.exponent Elkies28.K28R062.datum153.exponent Elkies28.K28R062.datum154.exponent
    Elkies28.K28R062.datum152.root Elkies28.K28R062.datum153.root Elkies28.K28R062.datum154.root
    12569 12570 12571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum152 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum152 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum153 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum153 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum154 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum154 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135715) =
      [(12569, 2), (12570, 2), (12571, 2)])

/-- Fully split scalar CSR row 135716, above 134873. -/
theorem row_135716 : ordinaryPi (FullData.A.row (135716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134873) := ⟨Elkies28.K28R062.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135716 : Fin 149155) 134873
    Elkies28.K28R062.datum156.translatedRoot Elkies28.K28R062.datum157.translatedRoot Elkies28.K28R062.datum158.translatedRoot
    Elkies28.K28R062.datum156.exponent Elkies28.K28R062.datum157.exponent Elkies28.K28R062.datum158.exponent
    Elkies28.K28R062.datum156.root Elkies28.K28R062.datum157.root Elkies28.K28R062.datum158.root
    12573 12574 12575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum156 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum156 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum157 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum157 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum158 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum158 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135716) =
      [(12573, 2), (12574, 2), (12575, 2)])

/-- Fully split scalar CSR row 135717, above 134917. -/
theorem row_135717 : ordinaryPi (FullData.A.row (135717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134917) := ⟨Elkies28.K28R062.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135717 : Fin 149155) 134917
    Elkies28.K28R062.datum160.translatedRoot Elkies28.K28R062.datum161.translatedRoot Elkies28.K28R062.datum162.translatedRoot
    Elkies28.K28R062.datum160.exponent Elkies28.K28R062.datum161.exponent Elkies28.K28R062.datum162.exponent
    Elkies28.K28R062.datum160.root Elkies28.K28R062.datum161.root Elkies28.K28R062.datum162.root
    12577 12578 12579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum160 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum160 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum161 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum161 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum162 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum162 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135717) =
      [(12577, 2), (12578, 2), (12579, 2)])

/-- Fully split scalar CSR row 135718, above 134999. -/
theorem row_135718 : ordinaryPi (FullData.A.row (135718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 134999) := ⟨Elkies28.K28R062.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135718 : Fin 149155) 134999
    Elkies28.K28R062.datum164.translatedRoot Elkies28.K28R062.datum165.translatedRoot Elkies28.K28R062.datum166.translatedRoot
    Elkies28.K28R062.datum164.exponent Elkies28.K28R062.datum165.exponent Elkies28.K28R062.datum166.exponent
    Elkies28.K28R062.datum164.root Elkies28.K28R062.datum165.root Elkies28.K28R062.datum166.root
    12581 12582 12583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum164 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum164 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum165 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum165 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum166 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum166 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135718) =
      [(12581, 2), (12582, 2), (12583, 2)])

/-- Fully split scalar CSR row 135719, above 135017. -/
theorem row_135719 : ordinaryPi (FullData.A.row (135719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135017) := ⟨Elkies28.K28R062.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135719 : Fin 149155) 135017
    Elkies28.K28R062.datum167.translatedRoot Elkies28.K28R062.datum168.translatedRoot Elkies28.K28R062.datum169.translatedRoot
    Elkies28.K28R062.datum167.exponent Elkies28.K28R062.datum168.exponent Elkies28.K28R062.datum169.exponent
    Elkies28.K28R062.datum167.root Elkies28.K28R062.datum168.root Elkies28.K28R062.datum169.root
    12584 12585 12586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum167 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum167 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum168 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum168 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum169 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum169 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135719) =
      [(12584, 2), (12585, 2), (12586, 2)])

/-- Fully split scalar CSR row 135720, above 135029. -/
theorem row_135720 : ordinaryPi (FullData.A.row (135720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135029) := ⟨Elkies28.K28R062.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135720 : Fin 149155) 135029
    Elkies28.K28R062.datum171.translatedRoot Elkies28.K28R062.datum172.translatedRoot Elkies28.K28R062.datum173.translatedRoot
    Elkies28.K28R062.datum171.exponent Elkies28.K28R062.datum172.exponent Elkies28.K28R062.datum173.exponent
    Elkies28.K28R062.datum171.root Elkies28.K28R062.datum172.root Elkies28.K28R062.datum173.root
    12588 12589 12590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum171 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum171 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum172 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum172 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum173 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum173 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135720) =
      [(12588, 2), (12589, 2), (12590, 2)])

/-- Fully split scalar CSR row 135721, above 135101. -/
theorem row_135721 : ordinaryPi (FullData.A.row (135721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135101) := ⟨Elkies28.K28R062.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135721 : Fin 149155) 135101
    Elkies28.K28R062.datum177.translatedRoot Elkies28.K28R062.datum178.translatedRoot Elkies28.K28R062.datum179.translatedRoot
    Elkies28.K28R062.datum177.exponent Elkies28.K28R062.datum178.exponent Elkies28.K28R062.datum179.exponent
    Elkies28.K28R062.datum177.root Elkies28.K28R062.datum178.root Elkies28.K28R062.datum179.root
    12594 12595 12596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum177 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum177 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum178 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum178 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum179 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum179 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135721) =
      [(12594, 2), (12595, 2), (12596, 2)])

/-- Fully split scalar CSR row 135722, above 135131. -/
theorem row_135722 : ordinaryPi (FullData.A.row (135722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135131) := ⟨Elkies28.K28R062.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135722 : Fin 149155) 135131
    Elkies28.K28R062.datum181.translatedRoot Elkies28.K28R062.datum182.translatedRoot Elkies28.K28R062.datum183.translatedRoot
    Elkies28.K28R062.datum181.exponent Elkies28.K28R062.datum182.exponent Elkies28.K28R062.datum183.exponent
    Elkies28.K28R062.datum181.root Elkies28.K28R062.datum182.root Elkies28.K28R062.datum183.root
    12598 12599 12600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum181 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum181 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum182 ∈ Elkies28.K28C062.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum182 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum183 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum183 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135722) =
      [(12598, 2), (12599, 2), (12600, 2)])

/-- Fully split scalar CSR row 135723, above 135173. -/
theorem row_135723 : ordinaryPi (FullData.A.row (135723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135173) := ⟨Elkies28.K28R062.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135723 : Fin 149155) 135173
    Elkies28.K28R062.datum185.translatedRoot Elkies28.K28R062.datum186.translatedRoot Elkies28.K28R062.datum187.translatedRoot
    Elkies28.K28R062.datum185.exponent Elkies28.K28R062.datum186.exponent Elkies28.K28R062.datum187.exponent
    Elkies28.K28R062.datum185.root Elkies28.K28R062.datum186.root Elkies28.K28R062.datum187.root
    12602 12603 12604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum185 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum185 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum186 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum186 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum187 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum187 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135723) =
      [(12602, 2), (12603, 2), (12604, 2)])

/-- Fully split scalar CSR row 135724, above 135181. -/
theorem row_135724 : ordinaryPi (FullData.A.row (135724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135181) := ⟨Elkies28.K28R062.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135724 : Fin 149155) 135181
    Elkies28.K28R062.datum188.translatedRoot Elkies28.K28R062.datum189.translatedRoot Elkies28.K28R062.datum190.translatedRoot
    Elkies28.K28R062.datum188.exponent Elkies28.K28R062.datum189.exponent Elkies28.K28R062.datum190.exponent
    Elkies28.K28R062.datum188.root Elkies28.K28R062.datum189.root Elkies28.K28R062.datum190.root
    12605 12606 12607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum188 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum188 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum189 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum189 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum190 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum190 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135724) =
      [(12605, 2), (12606, 2), (12607, 2)])

/-- Fully split scalar CSR row 135725, above 135281. -/
theorem row_135725 : ordinaryPi (FullData.A.row (135725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135281) := ⟨Elkies28.K28R062.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135725 : Fin 149155) 135281
    Elkies28.K28R062.datum196.translatedRoot Elkies28.K28R062.datum197.translatedRoot Elkies28.K28R062.datum198.translatedRoot
    Elkies28.K28R062.datum196.exponent Elkies28.K28R062.datum197.exponent Elkies28.K28R062.datum198.exponent
    Elkies28.K28R062.datum196.root Elkies28.K28R062.datum197.root Elkies28.K28R062.datum198.root
    12613 12614 12615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum196 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum196 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum197 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum197 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum198 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum198 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R062.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R062.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135725) =
      [(12613, 2), (12614, 2), (12615, 2)])

/-- Fully split scalar CSR row 135726, above 135391. -/
theorem row_135726 : ordinaryPi (FullData.A.row (135726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135391) := ⟨Elkies28.K28R063.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135726 : Fin 149155) 135391
    Elkies28.K28R063.datum002.translatedRoot Elkies28.K28R063.datum003.translatedRoot Elkies28.K28R063.datum004.translatedRoot
    Elkies28.K28R063.datum002.exponent Elkies28.K28R063.datum003.exponent Elkies28.K28R063.datum004.exponent
    Elkies28.K28R063.datum002.root Elkies28.K28R063.datum003.root Elkies28.K28R063.datum004.root
    12619 12620 12621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum002 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum002 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum003 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum003 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum004 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum004 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135726) =
      [(12619, 2), (12620, 2), (12621, 2)])

/-- Fully split scalar CSR row 135727, above 135403. -/
theorem row_135727 : ordinaryPi (FullData.A.row (135727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135403) := ⟨Elkies28.K28R063.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135727 : Fin 149155) 135403
    Elkies28.K28R063.datum005.translatedRoot Elkies28.K28R063.datum006.translatedRoot Elkies28.K28R063.datum007.translatedRoot
    Elkies28.K28R063.datum005.exponent Elkies28.K28R063.datum006.exponent Elkies28.K28R063.datum007.exponent
    Elkies28.K28R063.datum005.root Elkies28.K28R063.datum006.root Elkies28.K28R063.datum007.root
    12622 12623 12624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum005 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum005 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum006 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum006 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum007 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum007 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135727) =
      [(12622, 2), (12623, 2), (12624, 2)])

/-- Fully split scalar CSR row 135728, above 135409. -/
theorem row_135728 : ordinaryPi (FullData.A.row (135728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135409) := ⟨Elkies28.K28R063.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135728 : Fin 149155) 135409
    Elkies28.K28R063.datum008.translatedRoot Elkies28.K28R063.datum009.translatedRoot Elkies28.K28R063.datum010.translatedRoot
    Elkies28.K28R063.datum008.exponent Elkies28.K28R063.datum009.exponent Elkies28.K28R063.datum010.exponent
    Elkies28.K28R063.datum008.root Elkies28.K28R063.datum009.root Elkies28.K28R063.datum010.root
    12625 12626 12627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum008 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum008 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum009 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum009 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum010 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum010 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135728) =
      [(12625, 2), (12626, 2), (12627, 2)])

/-- Fully split scalar CSR row 135729, above 135511. -/
theorem row_135729 : ordinaryPi (FullData.A.row (135729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135511) := ⟨Elkies28.K28R063.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135729 : Fin 149155) 135511
    Elkies28.K28R063.datum016.translatedRoot Elkies28.K28R063.datum017.translatedRoot Elkies28.K28R063.datum018.translatedRoot
    Elkies28.K28R063.datum016.exponent Elkies28.K28R063.datum017.exponent Elkies28.K28R063.datum018.exponent
    Elkies28.K28R063.datum016.root Elkies28.K28R063.datum017.root Elkies28.K28R063.datum018.root
    12633 12634 12635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum016 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum016 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum017 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum017 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum018 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum018 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135729) =
      [(12633, 2), (12634, 2), (12635, 2)])

/-- Fully split scalar CSR row 135730, above 135623. -/
theorem row_135730 : ordinaryPi (FullData.A.row (135730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135623) := ⟨Elkies28.K28R063.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135730 : Fin 149155) 135623
    Elkies28.K28R063.datum026.translatedRoot Elkies28.K28R063.datum027.translatedRoot Elkies28.K28R063.datum028.translatedRoot
    Elkies28.K28R063.datum026.exponent Elkies28.K28R063.datum027.exponent Elkies28.K28R063.datum028.exponent
    Elkies28.K28R063.datum026.root Elkies28.K28R063.datum027.root Elkies28.K28R063.datum028.root
    12643 12644 12645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum026 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum026 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum027 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum027 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum028 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum028 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135730) =
      [(12643, 2), (12644, 2), (12645, 2)])

/-- Fully split scalar CSR row 135731, above 135697. -/
theorem row_135731 : ordinaryPi (FullData.A.row (135731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135697) := ⟨Elkies28.K28R063.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135731 : Fin 149155) 135697
    Elkies28.K28R063.datum032.translatedRoot Elkies28.K28R063.datum033.translatedRoot Elkies28.K28R063.datum034.translatedRoot
    Elkies28.K28R063.datum032.exponent Elkies28.K28R063.datum033.exponent Elkies28.K28R063.datum034.exponent
    Elkies28.K28R063.datum032.root Elkies28.K28R063.datum033.root Elkies28.K28R063.datum034.root
    12649 12650 12651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum032 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum032 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum033 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum033 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum034 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum034 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135731) =
      [(12649, 2), (12650, 2), (12651, 2)])

/-- Fully split scalar CSR row 135732, above 135727. -/
theorem row_135732 : ordinaryPi (FullData.A.row (135732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135727) := ⟨Elkies28.K28R063.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135732 : Fin 149155) 135727
    Elkies28.K28R063.datum037.translatedRoot Elkies28.K28R063.datum038.translatedRoot Elkies28.K28R063.datum039.translatedRoot
    Elkies28.K28R063.datum037.exponent Elkies28.K28R063.datum038.exponent Elkies28.K28R063.datum039.exponent
    Elkies28.K28R063.datum037.root Elkies28.K28R063.datum038.root Elkies28.K28R063.datum039.root
    12654 12655 12656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum037 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum037 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum038 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum038 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum039 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum039 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135732) =
      [(12654, 2), (12655, 2), (12656, 2)])

/-- Fully split scalar CSR row 135733, above 135743. -/
theorem row_135733 : ordinaryPi (FullData.A.row (135733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135743) := ⟨Elkies28.K28R063.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135733 : Fin 149155) 135743
    Elkies28.K28R063.datum041.translatedRoot Elkies28.K28R063.datum042.translatedRoot Elkies28.K28R063.datum043.translatedRoot
    Elkies28.K28R063.datum041.exponent Elkies28.K28R063.datum042.exponent Elkies28.K28R063.datum043.exponent
    Elkies28.K28R063.datum041.root Elkies28.K28R063.datum042.root Elkies28.K28R063.datum043.root
    12658 12659 12660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum041 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum041 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum042 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum042 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum043 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum043 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135733) =
      [(12658, 2), (12659, 2), (12660, 2)])

/-- Fully split scalar CSR row 135734, above 135799. -/
theorem row_135734 : ordinaryPi (FullData.A.row (135734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135799) := ⟨Elkies28.K28R063.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135734 : Fin 149155) 135799
    Elkies28.K28R063.datum044.translatedRoot Elkies28.K28R063.datum045.translatedRoot Elkies28.K28R063.datum046.translatedRoot
    Elkies28.K28R063.datum044.exponent Elkies28.K28R063.datum045.exponent Elkies28.K28R063.datum046.exponent
    Elkies28.K28R063.datum044.root Elkies28.K28R063.datum045.root Elkies28.K28R063.datum046.root
    12661 12662 12663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum044 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum044 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum045 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum045 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum046 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum046 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135734) =
      [(12661, 2), (12662, 2), (12663, 2)])

/-- Fully split scalar CSR row 135735, above 135841. -/
theorem row_135735 : ordinaryPi (FullData.A.row (135735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135841) := ⟨Elkies28.K28R063.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135735 : Fin 149155) 135841
    Elkies28.K28R063.datum048.translatedRoot Elkies28.K28R063.datum049.translatedRoot Elkies28.K28R063.datum050.translatedRoot
    Elkies28.K28R063.datum048.exponent Elkies28.K28R063.datum049.exponent Elkies28.K28R063.datum050.exponent
    Elkies28.K28R063.datum048.root Elkies28.K28R063.datum049.root Elkies28.K28R063.datum050.root
    12665 12666 12667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum048 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum048 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum049 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum049 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum050 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum050 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135735) =
      [(12665, 2), (12666, 2), (12667, 2)])

/-- Fully split scalar CSR row 135736, above 135887. -/
theorem row_135736 : ordinaryPi (FullData.A.row (135736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135887) := ⟨Elkies28.K28R063.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135736 : Fin 149155) 135887
    Elkies28.K28R063.datum052.translatedRoot Elkies28.K28R063.datum053.translatedRoot Elkies28.K28R063.datum054.translatedRoot
    Elkies28.K28R063.datum052.exponent Elkies28.K28R063.datum053.exponent Elkies28.K28R063.datum054.exponent
    Elkies28.K28R063.datum052.root Elkies28.K28R063.datum053.root Elkies28.K28R063.datum054.root
    12669 12670 12671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum052 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum052 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum053 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum053 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum054 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum054 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135736) =
      [(12669, 2), (12670, 2), (12671, 2)])

/-- Fully split scalar CSR row 135737, above 135899. -/
theorem row_135737 : ordinaryPi (FullData.A.row (135737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135899) := ⟨Elkies28.K28R063.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135737 : Fin 149155) 135899
    Elkies28.K28R063.datum055.translatedRoot Elkies28.K28R063.datum056.translatedRoot Elkies28.K28R063.datum057.translatedRoot
    Elkies28.K28R063.datum055.exponent Elkies28.K28R063.datum056.exponent Elkies28.K28R063.datum057.exponent
    Elkies28.K28R063.datum055.root Elkies28.K28R063.datum056.root Elkies28.K28R063.datum057.root
    12672 12673 12674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum055 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum055 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum056 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum056 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum057 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum057 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135737) =
      [(12672, 2), (12673, 2), (12674, 2)])

/-- Fully split scalar CSR row 135738, above 135913. -/
theorem row_135738 : ordinaryPi (FullData.A.row (135738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 135913) := ⟨Elkies28.K28R063.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135738 : Fin 149155) 135913
    Elkies28.K28R063.datum058.translatedRoot Elkies28.K28R063.datum059.translatedRoot Elkies28.K28R063.datum060.translatedRoot
    Elkies28.K28R063.datum058.exponent Elkies28.K28R063.datum059.exponent Elkies28.K28R063.datum060.exponent
    Elkies28.K28R063.datum058.root Elkies28.K28R063.datum059.root Elkies28.K28R063.datum060.root
    12675 12676 12677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum058 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum058 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum059 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum059 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum060 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum060 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135738) =
      [(12675, 2), (12676, 2), (12677, 2)])

/-- Fully split scalar CSR row 135739, above 136043. -/
theorem row_135739 : ordinaryPi (FullData.A.row (135739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 136043) := ⟨Elkies28.K28R063.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135739 : Fin 149155) 136043
    Elkies28.K28R063.datum063.translatedRoot Elkies28.K28R063.datum064.translatedRoot Elkies28.K28R063.datum065.translatedRoot
    Elkies28.K28R063.datum063.exponent Elkies28.K28R063.datum064.exponent Elkies28.K28R063.datum065.exponent
    Elkies28.K28R063.datum063.root Elkies28.K28R063.datum064.root Elkies28.K28R063.datum065.root
    12680 12681 12682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum063 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum063 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum064 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum064 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum065 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum065 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135739) =
      [(12680, 2), (12681, 2), (12682, 2)])

/-- Fully split scalar CSR row 135740, above 136067. -/
theorem row_135740 : ordinaryPi (FullData.A.row (135740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 136067) := ⟨Elkies28.K28R063.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135740 : Fin 149155) 136067
    Elkies28.K28R063.datum067.translatedRoot Elkies28.K28R063.datum068.translatedRoot Elkies28.K28R063.datum069.translatedRoot
    Elkies28.K28R063.datum067.exponent Elkies28.K28R063.datum068.exponent Elkies28.K28R063.datum069.exponent
    Elkies28.K28R063.datum067.root Elkies28.K28R063.datum068.root Elkies28.K28R063.datum069.root
    12684 12685 12686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum067 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum067 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum068 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum068 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum069 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum069 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135740) =
      [(12684, 2), (12685, 2), (12686, 2)])

/-- Fully split scalar CSR row 135741, above 136099. -/
theorem row_135741 : ordinaryPi (FullData.A.row (135741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 136099) := ⟨Elkies28.K28R063.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135741 : Fin 149155) 136099
    Elkies28.K28R063.datum072.translatedRoot Elkies28.K28R063.datum073.translatedRoot Elkies28.K28R063.datum074.translatedRoot
    Elkies28.K28R063.datum072.exponent Elkies28.K28R063.datum073.exponent Elkies28.K28R063.datum074.exponent
    Elkies28.K28R063.datum072.root Elkies28.K28R063.datum073.root Elkies28.K28R063.datum074.root
    12689 12690 12691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum072 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum072 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum073 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum073 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum074 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum074 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135741) =
      [(12689, 2), (12690, 2), (12691, 2)])

/-- Fully split scalar CSR row 135742, above 136237. -/
theorem row_135742 : ordinaryPi (FullData.A.row (135742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 136237) := ⟨Elkies28.K28R063.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135742 : Fin 149155) 136237
    Elkies28.K28R063.datum080.translatedRoot Elkies28.K28R063.datum081.translatedRoot Elkies28.K28R063.datum082.translatedRoot
    Elkies28.K28R063.datum080.exponent Elkies28.K28R063.datum081.exponent Elkies28.K28R063.datum082.exponent
    Elkies28.K28R063.datum080.root Elkies28.K28R063.datum081.root Elkies28.K28R063.datum082.root
    12697 12698 12699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum080 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum080 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum081 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum081 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum082 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum082 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135742) =
      [(12697, 2), (12698, 2), (12699, 2)])

/-- Fully split scalar CSR row 135743, above 136247. -/
theorem row_135743 : ordinaryPi (FullData.A.row (135743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 136247) := ⟨Elkies28.K28R063.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135743 : Fin 149155) 136247
    Elkies28.K28R063.datum083.translatedRoot Elkies28.K28R063.datum084.translatedRoot Elkies28.K28R063.datum085.translatedRoot
    Elkies28.K28R063.datum083.exponent Elkies28.K28R063.datum084.exponent Elkies28.K28R063.datum085.exponent
    Elkies28.K28R063.datum083.root Elkies28.K28R063.datum084.root Elkies28.K28R063.datum085.root
    12700 12701 12702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum083 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum083 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum084 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum084 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum085 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum085 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135743) =
      [(12700, 2), (12701, 2), (12702, 2)])

/-- Fully split scalar CSR row 135744, above 136327. -/
theorem row_135744 : ordinaryPi (FullData.A.row (135744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 136327) := ⟨Elkies28.K28R063.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135744 : Fin 149155) 136327
    Elkies28.K28R063.datum090.translatedRoot Elkies28.K28R063.datum091.translatedRoot Elkies28.K28R063.datum092.translatedRoot
    Elkies28.K28R063.datum090.exponent Elkies28.K28R063.datum091.exponent Elkies28.K28R063.datum092.exponent
    Elkies28.K28R063.datum090.root Elkies28.K28R063.datum091.root Elkies28.K28R063.datum092.root
    12707 12708 12709
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum090 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum090 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum091 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum091 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum092 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum092 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12709, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135744) =
      [(12707, 2), (12708, 2), (12709, 2)])

/-- Fully split scalar CSR row 135745, above 136373. -/
theorem row_135745 : ordinaryPi (FullData.A.row (135745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 136373) := ⟨Elkies28.K28R063.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135745 : Fin 149155) 136373
    Elkies28.K28R063.datum094.translatedRoot Elkies28.K28R063.datum095.translatedRoot Elkies28.K28R063.datum096.translatedRoot
    Elkies28.K28R063.datum094.exponent Elkies28.K28R063.datum095.exponent Elkies28.K28R063.datum096.exponent
    Elkies28.K28R063.datum094.root Elkies28.K28R063.datum095.root Elkies28.K28R063.datum096.root
    12711 12712 12713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum094 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum094 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum095 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum095 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum096 ∈ Elkies28.K28C063.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum096 ∈ Elkies28.K28T00N007.rawData := by
        rw [Elkies28.K28T00N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R063.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R063.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨12713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135745) =
      [(12711, 2), (12712, 2), (12713, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
