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
/-- Fully split scalar CSR row 145946, above 934187. -/
theorem row_145946 : ordinaryPi (FullData.A.row (145946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934187) := ⟨Elkies28.K28Z026.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145946 : Fin 149155) 934187
    Elkies28.K28Z026.datum270.translatedRoot Elkies28.K28Z026.datum271.translatedRoot Elkies28.K28Z026.datum272.translatedRoot
    Elkies28.K28Z026.datum270.exponent Elkies28.K28Z026.datum271.exponent Elkies28.K28Z026.datum272.exponent
    Elkies28.K28Z026.datum270.root Elkies28.K28Z026.datum271.root Elkies28.K28Z026.datum272.root
    73687 73688 73689
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum270 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum270 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum270 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum271 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum271 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum271 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum272 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum272 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum272 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73689, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145946) =
      [(73687, 2), (73688, 2), (73689, 2)])

/-- Fully split scalar CSR row 145947, above 934403. -/
theorem row_145947 : ordinaryPi (FullData.A.row (145947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934403) := ⟨Elkies28.K28Z026.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145947 : Fin 149155) 934403
    Elkies28.K28Z026.datum280.translatedRoot Elkies28.K28Z026.datum281.translatedRoot Elkies28.K28Z026.datum282.translatedRoot
    Elkies28.K28Z026.datum280.exponent Elkies28.K28Z026.datum281.exponent Elkies28.K28Z026.datum282.exponent
    Elkies28.K28Z026.datum280.root Elkies28.K28Z026.datum281.root Elkies28.K28Z026.datum282.root
    73697 73698 73699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum280 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum280 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum280 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum281 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum281 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum281 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum282 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum282 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum282 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145947) =
      [(73697, 2), (73698, 2), (73699, 2)])

/-- Fully split scalar CSR row 145948, above 934487. -/
theorem row_145948 : ordinaryPi (FullData.A.row (145948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934487) := ⟨Elkies28.K28Z026.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145948 : Fin 149155) 934487
    Elkies28.K28Z026.datum286.translatedRoot Elkies28.K28Z026.datum287.translatedRoot Elkies28.K28Z026.datum288.translatedRoot
    Elkies28.K28Z026.datum286.exponent Elkies28.K28Z026.datum287.exponent Elkies28.K28Z026.datum288.exponent
    Elkies28.K28Z026.datum286.root Elkies28.K28Z026.datum287.root Elkies28.K28Z026.datum288.root
    73703 73704 73705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum286 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum286 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum286 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum287 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum287 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum287 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum288 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum288 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum288 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145948) =
      [(73703, 2), (73704, 2), (73705, 2)])

/-- Fully split scalar CSR row 145949, above 934561. -/
theorem row_145949 : ordinaryPi (FullData.A.row (145949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934561) := ⟨Elkies28.K28Z026.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145949 : Fin 149155) 934561
    Elkies28.K28Z026.datum295.translatedRoot Elkies28.K28Z026.datum296.translatedRoot Elkies28.K28Z026.datum297.translatedRoot
    Elkies28.K28Z026.datum295.exponent Elkies28.K28Z026.datum296.exponent Elkies28.K28Z026.datum297.exponent
    Elkies28.K28Z026.datum295.root Elkies28.K28Z026.datum296.root Elkies28.K28Z026.datum297.root
    73712 73713 73714
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum295 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum295 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum295 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum296 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum296 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum296 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum297 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum297 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum297 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73714, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145949) =
      [(73712, 2), (73713, 2), (73714, 2)])

/-- Fully split scalar CSR row 145950, above 934639. -/
theorem row_145950 : ordinaryPi (FullData.A.row (145950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934639) := ⟨Elkies28.K28Z026.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145950 : Fin 149155) 934639
    Elkies28.K28Z026.datum301.translatedRoot Elkies28.K28Z026.datum302.translatedRoot Elkies28.K28Z026.datum303.translatedRoot
    Elkies28.K28Z026.datum301.exponent Elkies28.K28Z026.datum302.exponent Elkies28.K28Z026.datum303.exponent
    Elkies28.K28Z026.datum301.root Elkies28.K28Z026.datum302.root Elkies28.K28Z026.datum303.root
    73718 73719 73720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum301 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum301 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum301 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum302 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum302 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum302 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum303 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum303 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum303 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145950) =
      [(73718, 2), (73719, 2), (73720, 2)])

/-- Fully split scalar CSR row 145951, above 934721. -/
theorem row_145951 : ordinaryPi (FullData.A.row (145951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934721) := ⟨Elkies28.K28Z026.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145951 : Fin 149155) 934721
    Elkies28.K28Z026.datum305.translatedRoot Elkies28.K28Z026.datum306.translatedRoot Elkies28.K28Z026.datum307.translatedRoot
    Elkies28.K28Z026.datum305.exponent Elkies28.K28Z026.datum306.exponent Elkies28.K28Z026.datum307.exponent
    Elkies28.K28Z026.datum305.root Elkies28.K28Z026.datum306.root Elkies28.K28Z026.datum307.root
    73722 73723 73724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum305 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum305 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum305 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum306 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum306 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum306 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum307 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum307 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum307 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145951) =
      [(73722, 2), (73723, 2), (73724, 2)])

/-- Fully split scalar CSR row 145952, above 934723. -/
theorem row_145952 : ordinaryPi (FullData.A.row (145952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934723) := ⟨Elkies28.K28Z026.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145952 : Fin 149155) 934723
    Elkies28.K28Z026.datum308.translatedRoot Elkies28.K28Z026.datum309.translatedRoot Elkies28.K28Z026.datum310.translatedRoot
    Elkies28.K28Z026.datum308.exponent Elkies28.K28Z026.datum309.exponent Elkies28.K28Z026.datum310.exponent
    Elkies28.K28Z026.datum308.root Elkies28.K28Z026.datum309.root Elkies28.K28Z026.datum310.root
    73725 73726 73727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum308 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum308 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum308 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum309 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum309 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum309 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum310 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum310 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum310 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145952) =
      [(73725, 2), (73726, 2), (73727, 2)])

/-- Fully split scalar CSR row 145953, above 934811. -/
theorem row_145953 : ordinaryPi (FullData.A.row (145953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934811) := ⟨Elkies28.K28Z026.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145953 : Fin 149155) 934811
    Elkies28.K28Z026.datum315.translatedRoot Elkies28.K28Z026.datum316.translatedRoot Elkies28.K28Z026.datum317.translatedRoot
    Elkies28.K28Z026.datum315.exponent Elkies28.K28Z026.datum316.exponent Elkies28.K28Z026.datum317.exponent
    Elkies28.K28Z026.datum315.root Elkies28.K28Z026.datum316.root Elkies28.K28Z026.datum317.root
    73732 73733 73734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum315 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum315 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum315 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum316 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum316 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum316 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum317 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum317 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum317 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145953) =
      [(73732, 2), (73733, 2), (73734, 2)])

/-- Fully split scalar CSR row 145954, above 934861. -/
theorem row_145954 : ordinaryPi (FullData.A.row (145954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934861) := ⟨Elkies28.K28Z026.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145954 : Fin 149155) 934861
    Elkies28.K28Z026.datum319.translatedRoot Elkies28.K28Z026.datum320.translatedRoot Elkies28.K28Z026.datum321.translatedRoot
    Elkies28.K28Z026.datum319.exponent Elkies28.K28Z026.datum320.exponent Elkies28.K28Z026.datum321.exponent
    Elkies28.K28Z026.datum319.root Elkies28.K28Z026.datum320.root Elkies28.K28Z026.datum321.root
    73736 73737 73738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum319 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum319 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum319 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum320 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum320 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum320 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum321 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum321 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum321 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145954) =
      [(73736, 2), (73737, 2), (73738, 2)])

/-- Fully split scalar CSR row 145955, above 934883. -/
theorem row_145955 : ordinaryPi (FullData.A.row (145955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934883) := ⟨Elkies28.K28Z026.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145955 : Fin 149155) 934883
    Elkies28.K28Z026.datum322.translatedRoot Elkies28.K28Z026.datum323.translatedRoot Elkies28.K28Z026.datum324.translatedRoot
    Elkies28.K28Z026.datum322.exponent Elkies28.K28Z026.datum323.exponent Elkies28.K28Z026.datum324.exponent
    Elkies28.K28Z026.datum322.root Elkies28.K28Z026.datum323.root Elkies28.K28Z026.datum324.root
    73739 73740 73741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum322 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum322 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum322 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum323 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum323 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum323 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum324 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum324 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum324 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145955) =
      [(73739, 2), (73740, 2), (73741, 2)])

/-- Fully split scalar CSR row 145956, above 934897. -/
theorem row_145956 : ordinaryPi (FullData.A.row (145956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934897) := ⟨Elkies28.K28Z026.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145956 : Fin 149155) 934897
    Elkies28.K28Z026.datum327.translatedRoot Elkies28.K28Z026.datum328.translatedRoot Elkies28.K28Z026.datum329.translatedRoot
    Elkies28.K28Z026.datum327.exponent Elkies28.K28Z026.datum328.exponent Elkies28.K28Z026.datum329.exponent
    Elkies28.K28Z026.datum327.root Elkies28.K28Z026.datum328.root Elkies28.K28Z026.datum329.root
    73744 73745 73746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum327 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum327 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum327 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum328 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum328 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum328 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum329 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum329 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum329 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145956) =
      [(73744, 2), (73745, 2), (73746, 2)])

/-- Fully split scalar CSR row 145957, above 934943. -/
theorem row_145957 : ordinaryPi (FullData.A.row (145957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 934943) := ⟨Elkies28.K28Z026.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145957 : Fin 149155) 934943
    Elkies28.K28Z026.datum333.translatedRoot Elkies28.K28Z026.datum334.translatedRoot Elkies28.K28Z026.datum335.translatedRoot
    Elkies28.K28Z026.datum333.exponent Elkies28.K28Z026.datum334.exponent Elkies28.K28Z026.datum335.exponent
    Elkies28.K28Z026.datum333.root Elkies28.K28Z026.datum334.root Elkies28.K28Z026.datum335.root
    73750 73751 73752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum333 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum333 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum333 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum334 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum334 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum334 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum335 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum335 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum335 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145957) =
      [(73750, 2), (73751, 2), (73752, 2)])

/-- Fully split scalar CSR row 145958, above 935023. -/
theorem row_145958 : ordinaryPi (FullData.A.row (145958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 935023) := ⟨Elkies28.K28Z026.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145958 : Fin 149155) 935023
    Elkies28.K28Z026.datum340.translatedRoot Elkies28.K28Z026.datum341.translatedRoot Elkies28.K28Z026.datum342.translatedRoot
    Elkies28.K28Z026.datum340.exponent Elkies28.K28Z026.datum341.exponent Elkies28.K28Z026.datum342.exponent
    Elkies28.K28Z026.datum340.root Elkies28.K28Z026.datum341.root Elkies28.K28Z026.datum342.root
    73757 73758 73759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum340 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum340 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum340 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum341 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum341 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum341 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum342 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum342 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum342 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145958) =
      [(73757, 2), (73758, 2), (73759, 2)])

/-- Fully split scalar CSR row 145959, above 935303. -/
theorem row_145959 : ordinaryPi (FullData.A.row (145959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 935303) := ⟨Elkies28.K28Z026.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145959 : Fin 149155) 935303
    Elkies28.K28Z026.datum355.translatedRoot Elkies28.K28Z026.datum356.translatedRoot Elkies28.K28Z026.datum357.translatedRoot
    Elkies28.K28Z026.datum355.exponent Elkies28.K28Z026.datum356.exponent Elkies28.K28Z026.datum357.exponent
    Elkies28.K28Z026.datum355.root Elkies28.K28Z026.datum356.root Elkies28.K28Z026.datum357.root
    73772 73773 73774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum355 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum355 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum355 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum356 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum356 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum356 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum357 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum357 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum357 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145959) =
      [(73772, 2), (73773, 2), (73774, 2)])

/-- Fully split scalar CSR row 145960, above 935353. -/
theorem row_145960 : ordinaryPi (FullData.A.row (145960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 935353) := ⟨Elkies28.K28Z026.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145960 : Fin 149155) 935353
    Elkies28.K28Z026.datum359.translatedRoot Elkies28.K28Z026.datum360.translatedRoot Elkies28.K28Z026.datum361.translatedRoot
    Elkies28.K28Z026.datum359.exponent Elkies28.K28Z026.datum360.exponent Elkies28.K28Z026.datum361.exponent
    Elkies28.K28Z026.datum359.root Elkies28.K28Z026.datum360.root Elkies28.K28Z026.datum361.root
    73776 73777 73778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum359 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum359 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum359 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum360 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum360 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum360 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum361 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum361 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum361 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145960) =
      [(73776, 2), (73777, 2), (73778, 2)])

/-- Fully split scalar CSR row 145961, above 935393. -/
theorem row_145961 : ordinaryPi (FullData.A.row (145961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 935393) := ⟨Elkies28.K28Z026.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145961 : Fin 149155) 935393
    Elkies28.K28Z026.datum365.translatedRoot Elkies28.K28Z026.datum366.translatedRoot Elkies28.K28Z026.datum367.translatedRoot
    Elkies28.K28Z026.datum365.exponent Elkies28.K28Z026.datum366.exponent Elkies28.K28Z026.datum367.exponent
    Elkies28.K28Z026.datum365.root Elkies28.K28Z026.datum366.root Elkies28.K28Z026.datum367.root
    73782 73783 73784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum365 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum365 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum365 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum366 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum366 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum366 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum367 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum367 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum367 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145961) =
      [(73782, 2), (73783, 2), (73784, 2)])

/-- Fully split scalar CSR row 145962, above 935639. -/
theorem row_145962 : ordinaryPi (FullData.A.row (145962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 935639) := ⟨Elkies28.K28Z026.datum377.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145962 : Fin 149155) 935639
    Elkies28.K28Z026.datum377.translatedRoot Elkies28.K28Z026.datum378.translatedRoot Elkies28.K28Z026.datum379.translatedRoot
    Elkies28.K28Z026.datum377.exponent Elkies28.K28Z026.datum378.exponent Elkies28.K28Z026.datum379.exponent
    Elkies28.K28Z026.datum377.root Elkies28.K28Z026.datum378.root Elkies28.K28Z026.datum379.root
    73794 73795 73796
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum377 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum377 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum377 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum378 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum378 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum378 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum379 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum379 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum379 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73796, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145962) =
      [(73794, 2), (73795, 2), (73796, 2)])

/-- Fully split scalar CSR row 145963, above 935651. -/
theorem row_145963 : ordinaryPi (FullData.A.row (145963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 935651) := ⟨Elkies28.K28Z026.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145963 : Fin 149155) 935651
    Elkies28.K28Z026.datum380.translatedRoot Elkies28.K28Z026.datum381.translatedRoot Elkies28.K28Z026.datum382.translatedRoot
    Elkies28.K28Z026.datum380.exponent Elkies28.K28Z026.datum381.exponent Elkies28.K28Z026.datum382.exponent
    Elkies28.K28Z026.datum380.root Elkies28.K28Z026.datum381.root Elkies28.K28Z026.datum382.root
    73797 73798 73799
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum380 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum380 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum380 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum381 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum381 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum381 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum382 ∈ Elkies28.K28C368.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum382 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum382 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73799, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145963) =
      [(73797, 2), (73798, 2), (73799, 2)])

/-- Fully split scalar CSR row 145964, above 935653. -/
theorem row_145964 : ordinaryPi (FullData.A.row (145964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 935653) := ⟨Elkies28.K28Z026.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145964 : Fin 149155) 935653
    Elkies28.K28Z026.datum383.translatedRoot Elkies28.K28Z026.datum384.translatedRoot Elkies28.K28Z026.datum385.translatedRoot
    Elkies28.K28Z026.datum383.exponent Elkies28.K28Z026.datum384.exponent Elkies28.K28Z026.datum385.exponent
    Elkies28.K28Z026.datum383.root Elkies28.K28Z026.datum384.root Elkies28.K28Z026.datum385.root
    73800 73801 73802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum383 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum383 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum383 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum384 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum384 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum384 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum385 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum385 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum385 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145964) =
      [(73800, 2), (73801, 2), (73802, 2)])

/-- Fully split scalar CSR row 145965, above 935699. -/
theorem row_145965 : ordinaryPi (FullData.A.row (145965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 935699) := ⟨Elkies28.K28Z026.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145965 : Fin 149155) 935699
    Elkies28.K28Z026.datum386.translatedRoot Elkies28.K28Z026.datum387.translatedRoot Elkies28.K28Z026.datum388.translatedRoot
    Elkies28.K28Z026.datum386.exponent Elkies28.K28Z026.datum387.exponent Elkies28.K28Z026.datum388.exponent
    Elkies28.K28Z026.datum386.root Elkies28.K28Z026.datum387.root Elkies28.K28Z026.datum388.root
    73803 73804 73805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum386 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum386 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum386 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum387 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum387 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum387 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum388 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum388 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum388 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145965) =
      [(73803, 2), (73804, 2), (73805, 2)])

/-- Fully split scalar CSR row 145966, above 935761. -/
theorem row_145966 : ordinaryPi (FullData.A.row (145966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 935761) := ⟨Elkies28.K28Z026.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145966 : Fin 149155) 935761
    Elkies28.K28Z026.datum391.translatedRoot Elkies28.K28Z026.datum392.translatedRoot Elkies28.K28Z026.datum393.translatedRoot
    Elkies28.K28Z026.datum391.exponent Elkies28.K28Z026.datum392.exponent Elkies28.K28Z026.datum393.exponent
    Elkies28.K28Z026.datum391.root Elkies28.K28Z026.datum392.root Elkies28.K28Z026.datum393.root
    73808 73809 73810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum391 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum391 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum391 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum392 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum392 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum392 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum393 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum393 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum393 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145966) =
      [(73808, 2), (73809, 2), (73810, 2)])

/-- Fully split scalar CSR row 145967, above 935777. -/
theorem row_145967 : ordinaryPi (FullData.A.row (145967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 935777) := ⟨Elkies28.K28Z026.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145967 : Fin 149155) 935777
    Elkies28.K28Z026.datum395.translatedRoot Elkies28.K28Z026.datum396.translatedRoot Elkies28.K28Z026.datum397.translatedRoot
    Elkies28.K28Z026.datum395.exponent Elkies28.K28Z026.datum396.exponent Elkies28.K28Z026.datum397.exponent
    Elkies28.K28Z026.datum395.root Elkies28.K28Z026.datum396.root Elkies28.K28Z026.datum397.root
    73812 73813 73814
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum395 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum395 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum395 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum396 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum396 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum396 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum397 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum397 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum397 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73814, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145967) =
      [(73812, 2), (73813, 2), (73814, 2)])

/-- Fully split scalar CSR row 145968, above 935843. -/
theorem row_145968 : ordinaryPi (FullData.A.row (145968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 935843) := ⟨Elkies28.K28Z026.datum400.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145968 : Fin 149155) 935843
    Elkies28.K28Z026.datum400.translatedRoot Elkies28.K28Z026.datum401.translatedRoot Elkies28.K28Z026.datum402.translatedRoot
    Elkies28.K28Z026.datum400.exponent Elkies28.K28Z026.datum401.exponent Elkies28.K28Z026.datum402.exponent
    Elkies28.K28Z026.datum400.root Elkies28.K28Z026.datum401.root Elkies28.K28Z026.datum402.root
    73817 73818 73819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum400 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum400 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum400 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum401 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum401 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum401 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum402 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum402 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum402 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145968) =
      [(73817, 2), (73818, 2), (73819, 2)])

/-- Fully split scalar CSR row 145969, above 936007. -/
theorem row_145969 : ordinaryPi (FullData.A.row (145969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936007) := ⟨Elkies28.K28Z026.datum405.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145969 : Fin 149155) 936007
    Elkies28.K28Z026.datum405.translatedRoot Elkies28.K28Z026.datum406.translatedRoot Elkies28.K28Z026.datum407.translatedRoot
    Elkies28.K28Z026.datum405.exponent Elkies28.K28Z026.datum406.exponent Elkies28.K28Z026.datum407.exponent
    Elkies28.K28Z026.datum405.root Elkies28.K28Z026.datum406.root Elkies28.K28Z026.datum407.root
    73822 73823 73824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum405 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum405 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum405 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum406 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum406 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum406 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum407 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum407 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum407 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145969) =
      [(73822, 2), (73823, 2), (73824, 2)])

/-- Fully split scalar CSR row 145970, above 936197. -/
theorem row_145970 : ordinaryPi (FullData.A.row (145970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936197) := ⟨Elkies28.K28Z026.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145970 : Fin 149155) 936197
    Elkies28.K28Z026.datum415.translatedRoot Elkies28.K28Z026.datum416.translatedRoot Elkies28.K28Z026.datum417.translatedRoot
    Elkies28.K28Z026.datum415.exponent Elkies28.K28Z026.datum416.exponent Elkies28.K28Z026.datum417.exponent
    Elkies28.K28Z026.datum415.root Elkies28.K28Z026.datum416.root Elkies28.K28Z026.datum417.root
    73832 73833 73834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum415 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum415 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum415 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum416 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum416 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum416 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum417 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum417 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum417 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145970) =
      [(73832, 2), (73833, 2), (73834, 2)])

/-- Fully split scalar CSR row 145971, above 936203. -/
theorem row_145971 : ordinaryPi (FullData.A.row (145971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936203) := ⟨Elkies28.K28Z026.datum418.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145971 : Fin 149155) 936203
    Elkies28.K28Z026.datum418.translatedRoot Elkies28.K28Z026.datum419.translatedRoot Elkies28.K28Z026.datum420.translatedRoot
    Elkies28.K28Z026.datum418.exponent Elkies28.K28Z026.datum419.exponent Elkies28.K28Z026.datum420.exponent
    Elkies28.K28Z026.datum418.root Elkies28.K28Z026.datum419.root Elkies28.K28Z026.datum420.root
    73835 73836 73837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum418 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum418 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum418 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum419 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum419 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum419 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum420 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum420 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum420 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145971) =
      [(73835, 2), (73836, 2), (73837, 2)])

/-- Fully split scalar CSR row 145972, above 936223. -/
theorem row_145972 : ordinaryPi (FullData.A.row (145972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936223) := ⟨Elkies28.K28Z026.datum421.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145972 : Fin 149155) 936223
    Elkies28.K28Z026.datum421.translatedRoot Elkies28.K28Z026.datum422.translatedRoot Elkies28.K28Z026.datum423.translatedRoot
    Elkies28.K28Z026.datum421.exponent Elkies28.K28Z026.datum422.exponent Elkies28.K28Z026.datum423.exponent
    Elkies28.K28Z026.datum421.root Elkies28.K28Z026.datum422.root Elkies28.K28Z026.datum423.root
    73838 73839 73840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum421 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum421 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum421 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum422 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum422 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum422 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum423 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum423 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum423 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145972) =
      [(73838, 2), (73839, 2), (73840, 2)])

/-- Fully split scalar CSR row 145973, above 936281. -/
theorem row_145973 : ordinaryPi (FullData.A.row (145973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936281) := ⟨Elkies28.K28Z026.datum426.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145973 : Fin 149155) 936281
    Elkies28.K28Z026.datum426.translatedRoot Elkies28.K28Z026.datum427.translatedRoot Elkies28.K28Z026.datum428.translatedRoot
    Elkies28.K28Z026.datum426.exponent Elkies28.K28Z026.datum427.exponent Elkies28.K28Z026.datum428.exponent
    Elkies28.K28Z026.datum426.root Elkies28.K28Z026.datum427.root Elkies28.K28Z026.datum428.root
    73843 73844 73845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum426 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum426 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum426 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum427 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum427 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum427 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum428 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum428 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum428 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145973) =
      [(73843, 2), (73844, 2), (73845, 2)])

/-- Fully split scalar CSR row 145974, above 936493. -/
theorem row_145974 : ordinaryPi (FullData.A.row (145974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936493) := ⟨Elkies28.K28Z026.datum436.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145974 : Fin 149155) 936493
    Elkies28.K28Z026.datum436.translatedRoot Elkies28.K28Z026.datum437.translatedRoot Elkies28.K28Z026.datum438.translatedRoot
    Elkies28.K28Z026.datum436.exponent Elkies28.K28Z026.datum437.exponent Elkies28.K28Z026.datum438.exponent
    Elkies28.K28Z026.datum436.root Elkies28.K28Z026.datum437.root Elkies28.K28Z026.datum438.root
    73853 73854 73855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum436 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum436 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum436 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum437 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum437 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum437 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum438 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum438 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum438 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145974) =
      [(73853, 2), (73854, 2), (73855, 2)])

/-- Fully split scalar CSR row 145975, above 936539. -/
theorem row_145975 : ordinaryPi (FullData.A.row (145975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936539) := ⟨Elkies28.K28Z026.datum442.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145975 : Fin 149155) 936539
    Elkies28.K28Z026.datum442.translatedRoot Elkies28.K28Z026.datum443.translatedRoot Elkies28.K28Z026.datum444.translatedRoot
    Elkies28.K28Z026.datum442.exponent Elkies28.K28Z026.datum443.exponent Elkies28.K28Z026.datum444.exponent
    Elkies28.K28Z026.datum442.root Elkies28.K28Z026.datum443.root Elkies28.K28Z026.datum444.root
    73859 73860 73861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum442 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum442 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum442 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum443 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum443 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum443 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum444 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum444 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum444 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145975) =
      [(73859, 2), (73860, 2), (73861, 2)])

/-- Fully split scalar CSR row 145976, above 936557. -/
theorem row_145976 : ordinaryPi (FullData.A.row (145976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936557) := ⟨Elkies28.K28Z026.datum445.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145976 : Fin 149155) 936557
    Elkies28.K28Z026.datum445.translatedRoot Elkies28.K28Z026.datum446.translatedRoot Elkies28.K28Z026.datum447.translatedRoot
    Elkies28.K28Z026.datum445.exponent Elkies28.K28Z026.datum446.exponent Elkies28.K28Z026.datum447.exponent
    Elkies28.K28Z026.datum445.root Elkies28.K28Z026.datum446.root Elkies28.K28Z026.datum447.root
    73862 73863 73864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum445 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum445 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum445 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum446 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum446 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum446 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum447 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum447 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum447 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145976) =
      [(73862, 2), (73863, 2), (73864, 2)])

/-- Fully split scalar CSR row 145977, above 936667. -/
theorem row_145977 : ordinaryPi (FullData.A.row (145977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936667) := ⟨Elkies28.K28Z026.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145977 : Fin 149155) 936667
    Elkies28.K28Z026.datum452.translatedRoot Elkies28.K28Z026.datum453.translatedRoot Elkies28.K28Z026.datum454.translatedRoot
    Elkies28.K28Z026.datum452.exponent Elkies28.K28Z026.datum453.exponent Elkies28.K28Z026.datum454.exponent
    Elkies28.K28Z026.datum452.root Elkies28.K28Z026.datum453.root Elkies28.K28Z026.datum454.root
    73869 73870 73871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum452 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum452 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum452 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum453 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum453 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum453 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum454 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum454 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum454 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145977) =
      [(73869, 2), (73870, 2), (73871, 2)])

/-- Fully split scalar CSR row 145978, above 936697. -/
theorem row_145978 : ordinaryPi (FullData.A.row (145978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936697) := ⟨Elkies28.K28Z026.datum457.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145978 : Fin 149155) 936697
    Elkies28.K28Z026.datum457.translatedRoot Elkies28.K28Z026.datum458.translatedRoot Elkies28.K28Z026.datum459.translatedRoot
    Elkies28.K28Z026.datum457.exponent Elkies28.K28Z026.datum458.exponent Elkies28.K28Z026.datum459.exponent
    Elkies28.K28Z026.datum457.root Elkies28.K28Z026.datum458.root Elkies28.K28Z026.datum459.root
    73874 73875 73876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum457 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum457 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum457 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum458 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum458 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum458 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum459 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum459 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum459 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145978) =
      [(73874, 2), (73875, 2), (73876, 2)])

/-- Fully split scalar CSR row 145979, above 936713. -/
theorem row_145979 : ordinaryPi (FullData.A.row (145979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936713) := ⟨Elkies28.K28Z026.datum461.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145979 : Fin 149155) 936713
    Elkies28.K28Z026.datum461.translatedRoot Elkies28.K28Z026.datum462.translatedRoot Elkies28.K28Z026.datum463.translatedRoot
    Elkies28.K28Z026.datum461.exponent Elkies28.K28Z026.datum462.exponent Elkies28.K28Z026.datum463.exponent
    Elkies28.K28Z026.datum461.root Elkies28.K28Z026.datum462.root Elkies28.K28Z026.datum463.root
    73878 73879 73880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum461 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum461 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum461 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum462 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum462 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum462 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum463 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum463 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum463 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145979) =
      [(73878, 2), (73879, 2), (73880, 2)])

/-- Fully split scalar CSR row 145980, above 936811. -/
theorem row_145980 : ordinaryPi (FullData.A.row (145980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936811) := ⟨Elkies28.K28Z026.datum467.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145980 : Fin 149155) 936811
    Elkies28.K28Z026.datum467.translatedRoot Elkies28.K28Z026.datum468.translatedRoot Elkies28.K28Z026.datum469.translatedRoot
    Elkies28.K28Z026.datum467.exponent Elkies28.K28Z026.datum468.exponent Elkies28.K28Z026.datum469.exponent
    Elkies28.K28Z026.datum467.root Elkies28.K28Z026.datum468.root Elkies28.K28Z026.datum469.root
    73884 73885 73886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum467 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum467 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum467 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum468 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum468 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum468 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum469 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum469 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum469 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145980) =
      [(73884, 2), (73885, 2), (73886, 2)])

/-- Fully split scalar CSR row 145981, above 936869. -/
theorem row_145981 : ordinaryPi (FullData.A.row (145981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936869) := ⟨Elkies28.K28Z026.datum471.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145981 : Fin 149155) 936869
    Elkies28.K28Z026.datum471.translatedRoot Elkies28.K28Z026.datum472.translatedRoot Elkies28.K28Z026.datum473.translatedRoot
    Elkies28.K28Z026.datum471.exponent Elkies28.K28Z026.datum472.exponent Elkies28.K28Z026.datum473.exponent
    Elkies28.K28Z026.datum471.root Elkies28.K28Z026.datum472.root Elkies28.K28Z026.datum473.root
    73888 73889 73890
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum471 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum471 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum471 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum472 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum472 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum472 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum473 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum473 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum473 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73890, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145981) =
      [(73888, 2), (73889, 2), (73890, 2)])

/-- Fully split scalar CSR row 145982, above 936941. -/
theorem row_145982 : ordinaryPi (FullData.A.row (145982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 936941) := ⟨Elkies28.K28Z026.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145982 : Fin 149155) 936941
    Elkies28.K28Z026.datum478.translatedRoot Elkies28.K28Z026.datum479.translatedRoot Elkies28.K28Z026.datum480.translatedRoot
    Elkies28.K28Z026.datum478.exponent Elkies28.K28Z026.datum479.exponent Elkies28.K28Z026.datum480.exponent
    Elkies28.K28Z026.datum478.root Elkies28.K28Z026.datum479.root Elkies28.K28Z026.datum480.root
    73895 73896 73897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum478 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum478 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum478 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum479 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum479 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum479 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum480 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum480 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum480 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145982) =
      [(73895, 2), (73896, 2), (73897, 2)])

/-- Fully split scalar CSR row 145983, above 937463. -/
theorem row_145983 : ordinaryPi (FullData.A.row (145983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 937463) := ⟨Elkies28.K28Z026.datum496.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145983 : Fin 149155) 937463
    Elkies28.K28Z026.datum496.translatedRoot Elkies28.K28Z026.datum497.translatedRoot Elkies28.K28Z026.datum498.translatedRoot
    Elkies28.K28Z026.datum496.exponent Elkies28.K28Z026.datum497.exponent Elkies28.K28Z026.datum498.exponent
    Elkies28.K28Z026.datum496.root Elkies28.K28Z026.datum497.root Elkies28.K28Z026.datum498.root
    73913 73914 73915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum496 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum496 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum496 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum497 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum497 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum497 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum498 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum498 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum498 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145983) =
      [(73913, 2), (73914, 2), (73915, 2)])

/-- Fully split scalar CSR row 145984, above 937571. -/
theorem row_145984 : ordinaryPi (FullData.A.row (145984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 937571) := ⟨Elkies28.K28Z026.datum504.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145984 : Fin 149155) 937571
    Elkies28.K28Z026.datum504.translatedRoot Elkies28.K28Z026.datum505.translatedRoot Elkies28.K28Z026.datum506.translatedRoot
    Elkies28.K28Z026.datum504.exponent Elkies28.K28Z026.datum505.exponent Elkies28.K28Z026.datum506.exponent
    Elkies28.K28Z026.datum504.root Elkies28.K28Z026.datum505.root Elkies28.K28Z026.datum506.root
    73921 73922 73923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum504 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum504 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum504 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum505 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum505 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum505 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum506 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum506 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum506 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145984) =
      [(73921, 2), (73922, 2), (73923, 2)])

/-- Fully split scalar CSR row 145985, above 937679. -/
theorem row_145985 : ordinaryPi (FullData.A.row (145985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 937679) := ⟨Elkies28.K28Z026.datum512.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145985 : Fin 149155) 937679
    Elkies28.K28Z026.datum512.translatedRoot Elkies28.K28Z026.datum513.translatedRoot Elkies28.K28Z026.datum514.translatedRoot
    Elkies28.K28Z026.datum512.exponent Elkies28.K28Z026.datum513.exponent Elkies28.K28Z026.datum514.exponent
    Elkies28.K28Z026.datum512.root Elkies28.K28Z026.datum513.root Elkies28.K28Z026.datum514.root
    73929 73930 73931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum512 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum512 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum512 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum513 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum513 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum513 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum514 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum514 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum514 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145985) =
      [(73929, 2), (73930, 2), (73931, 2)])

/-- Fully split scalar CSR row 145986, above 937949. -/
theorem row_145986 : ordinaryPi (FullData.A.row (145986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 937949) := ⟨Elkies28.K28Z026.datum524.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145986 : Fin 149155) 937949
    Elkies28.K28Z026.datum524.translatedRoot Elkies28.K28Z026.datum525.translatedRoot Elkies28.K28Z026.datum526.translatedRoot
    Elkies28.K28Z026.datum524.exponent Elkies28.K28Z026.datum525.exponent Elkies28.K28Z026.datum526.exponent
    Elkies28.K28Z026.datum524.root Elkies28.K28Z026.datum525.root Elkies28.K28Z026.datum526.root
    73941 73942 73943
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum524 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum524 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum524 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum525 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum525 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum525 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum526 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum526 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum526 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73943, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145986) =
      [(73941, 2), (73942, 2), (73943, 2)])

/-- Fully split scalar CSR row 145987, above 937969. -/
theorem row_145987 : ordinaryPi (FullData.A.row (145987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 937969) := ⟨Elkies28.K28Z026.datum527.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145987 : Fin 149155) 937969
    Elkies28.K28Z026.datum527.translatedRoot Elkies28.K28Z026.datum528.translatedRoot Elkies28.K28Z026.datum529.translatedRoot
    Elkies28.K28Z026.datum527.exponent Elkies28.K28Z026.datum528.exponent Elkies28.K28Z026.datum529.exponent
    Elkies28.K28Z026.datum527.root Elkies28.K28Z026.datum528.root Elkies28.K28Z026.datum529.root
    73944 73945 73946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum527 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum527 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum527 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum528 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum528 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum528 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum529 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum529 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum529 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145987) =
      [(73944, 2), (73945, 2), (73946, 2)])

/-- Fully split scalar CSR row 145988, above 938059. -/
theorem row_145988 : ordinaryPi (FullData.A.row (145988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938059) := ⟨Elkies28.K28Z026.datum536.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145988 : Fin 149155) 938059
    Elkies28.K28Z026.datum536.translatedRoot Elkies28.K28Z026.datum537.translatedRoot Elkies28.K28Z026.datum538.translatedRoot
    Elkies28.K28Z026.datum536.exponent Elkies28.K28Z026.datum537.exponent Elkies28.K28Z026.datum538.exponent
    Elkies28.K28Z026.datum536.root Elkies28.K28Z026.datum537.root Elkies28.K28Z026.datum538.root
    73953 73954 73955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum536 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum536 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum536 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum537 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum537 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum537 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum538 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum538 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum538 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145988) =
      [(73953, 2), (73954, 2), (73955, 2)])

/-- Fully split scalar CSR row 145989, above 938071. -/
theorem row_145989 : ordinaryPi (FullData.A.row (145989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938071) := ⟨Elkies28.K28Z026.datum539.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145989 : Fin 149155) 938071
    Elkies28.K28Z026.datum539.translatedRoot Elkies28.K28Z026.datum540.translatedRoot Elkies28.K28Z026.datum541.translatedRoot
    Elkies28.K28Z026.datum539.exponent Elkies28.K28Z026.datum540.exponent Elkies28.K28Z026.datum541.exponent
    Elkies28.K28Z026.datum539.root Elkies28.K28Z026.datum540.root Elkies28.K28Z026.datum541.root
    73956 73957 73958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum539 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum539 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum539 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum540 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum540 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum540 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum541 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum541 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum541 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145989) =
      [(73956, 2), (73957, 2), (73958, 2)])

/-- Fully split scalar CSR row 145990, above 938183. -/
theorem row_145990 : ordinaryPi (FullData.A.row (145990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938183) := ⟨Elkies28.K28Z026.datum544.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145990 : Fin 149155) 938183
    Elkies28.K28Z026.datum544.translatedRoot Elkies28.K28Z026.datum545.translatedRoot Elkies28.K28Z026.datum546.translatedRoot
    Elkies28.K28Z026.datum544.exponent Elkies28.K28Z026.datum545.exponent Elkies28.K28Z026.datum546.exponent
    Elkies28.K28Z026.datum544.root Elkies28.K28Z026.datum545.root Elkies28.K28Z026.datum546.root
    73961 73962 73963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum544 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum544 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum544 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum545 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum545 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum545 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum546 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum546 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum546 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145990) =
      [(73961, 2), (73962, 2), (73963, 2)])

/-- Fully split scalar CSR row 145991, above 938219. -/
theorem row_145991 : ordinaryPi (FullData.A.row (145991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938219) := ⟨Elkies28.K28Z026.datum547.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145991 : Fin 149155) 938219
    Elkies28.K28Z026.datum547.translatedRoot Elkies28.K28Z026.datum548.translatedRoot Elkies28.K28Z026.datum549.translatedRoot
    Elkies28.K28Z026.datum547.exponent Elkies28.K28Z026.datum548.exponent Elkies28.K28Z026.datum549.exponent
    Elkies28.K28Z026.datum547.root Elkies28.K28Z026.datum548.root Elkies28.K28Z026.datum549.root
    73964 73965 73966
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum547 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum547 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum547 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum548 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum548 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum548 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum549 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum549 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum549 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73966, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145991) =
      [(73964, 2), (73965, 2), (73966, 2)])

/-- Fully split scalar CSR row 145992, above 938323. -/
theorem row_145992 : ordinaryPi (FullData.A.row (145992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938323) := ⟨Elkies28.K28Z026.datum555.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145992 : Fin 149155) 938323
    Elkies28.K28Z026.datum555.translatedRoot Elkies28.K28Z026.datum556.translatedRoot Elkies28.K28Z026.datum557.translatedRoot
    Elkies28.K28Z026.datum555.exponent Elkies28.K28Z026.datum556.exponent Elkies28.K28Z026.datum557.exponent
    Elkies28.K28Z026.datum555.root Elkies28.K28Z026.datum556.root Elkies28.K28Z026.datum557.root
    73972 73973 73974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum555 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum555 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum555 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum556 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum556 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum556 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum557 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum557 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum557 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145992) =
      [(73972, 2), (73973, 2), (73974, 2)])

/-- Fully split scalar CSR row 145993, above 938347. -/
theorem row_145993 : ordinaryPi (FullData.A.row (145993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938347) := ⟨Elkies28.K28Z026.datum559.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145993 : Fin 149155) 938347
    Elkies28.K28Z026.datum559.translatedRoot Elkies28.K28Z026.datum560.translatedRoot Elkies28.K28Z026.datum561.translatedRoot
    Elkies28.K28Z026.datum559.exponent Elkies28.K28Z026.datum560.exponent Elkies28.K28Z026.datum561.exponent
    Elkies28.K28Z026.datum559.root Elkies28.K28Z026.datum560.root Elkies28.K28Z026.datum561.root
    73976 73977 73978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum559 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum559 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum559 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum560 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum560 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum560 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum561 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum561 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum561 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145993) =
      [(73976, 2), (73977, 2), (73978, 2)])

/-- Fully split scalar CSR row 145994, above 938351. -/
theorem row_145994 : ordinaryPi (FullData.A.row (145994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938351) := ⟨Elkies28.K28Z026.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145994 : Fin 149155) 938351
    Elkies28.K28Z026.datum562.translatedRoot Elkies28.K28Z026.datum563.translatedRoot Elkies28.K28Z026.datum564.translatedRoot
    Elkies28.K28Z026.datum562.exponent Elkies28.K28Z026.datum563.exponent Elkies28.K28Z026.datum564.exponent
    Elkies28.K28Z026.datum562.root Elkies28.K28Z026.datum563.root Elkies28.K28Z026.datum564.root
    73979 73980 73981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum562 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum562 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum562 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum563 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum563 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum563 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum564 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum564 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum564 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145994) =
      [(73979, 2), (73980, 2), (73981, 2)])

/-- Fully split scalar CSR row 145995, above 938359. -/
theorem row_145995 : ordinaryPi (FullData.A.row (145995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938359) := ⟨Elkies28.K28Z026.datum565.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145995 : Fin 149155) 938359
    Elkies28.K28Z026.datum565.translatedRoot Elkies28.K28Z026.datum566.translatedRoot Elkies28.K28Z026.datum567.translatedRoot
    Elkies28.K28Z026.datum565.exponent Elkies28.K28Z026.datum566.exponent Elkies28.K28Z026.datum567.exponent
    Elkies28.K28Z026.datum565.root Elkies28.K28Z026.datum566.root Elkies28.K28Z026.datum567.root
    73982 73983 73984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum565 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum565 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum565 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum566 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum566 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum566 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum567 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum567 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum567 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145995) =
      [(73982, 2), (73983, 2), (73984, 2)])

/-- Fully split scalar CSR row 145996, above 938437. -/
theorem row_145996 : ordinaryPi (FullData.A.row (145996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938437) := ⟨Elkies28.K28Z026.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145996 : Fin 149155) 938437
    Elkies28.K28Z026.datum571.translatedRoot Elkies28.K28Z026.datum572.translatedRoot Elkies28.K28Z026.datum573.translatedRoot
    Elkies28.K28Z026.datum571.exponent Elkies28.K28Z026.datum572.exponent Elkies28.K28Z026.datum573.exponent
    Elkies28.K28Z026.datum571.root Elkies28.K28Z026.datum572.root Elkies28.K28Z026.datum573.root
    73988 73989 73990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum571 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum571 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum571 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum572 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum572 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum572 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum573 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum573 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum573 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145996) =
      [(73988, 2), (73989, 2), (73990, 2)])

/-- Fully split scalar CSR row 145997, above 938491. -/
theorem row_145997 : ordinaryPi (FullData.A.row (145997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938491) := ⟨Elkies28.K28Z026.datum576.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145997 : Fin 149155) 938491
    Elkies28.K28Z026.datum576.translatedRoot Elkies28.K28Z026.datum577.translatedRoot Elkies28.K28Z026.datum578.translatedRoot
    Elkies28.K28Z026.datum576.exponent Elkies28.K28Z026.datum577.exponent Elkies28.K28Z026.datum578.exponent
    Elkies28.K28Z026.datum576.root Elkies28.K28Z026.datum577.root Elkies28.K28Z026.datum578.root
    73993 73994 73995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum576 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum576 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum576 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum577 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum577 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum577 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum578 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum578 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum578 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145997) =
      [(73993, 2), (73994, 2), (73995, 2)])

/-- Fully split scalar CSR row 145998, above 938533. -/
theorem row_145998 : ordinaryPi (FullData.A.row (145998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938533) := ⟨Elkies28.K28Z026.datum579.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145998 : Fin 149155) 938533
    Elkies28.K28Z026.datum579.translatedRoot Elkies28.K28Z026.datum580.translatedRoot Elkies28.K28Z026.datum581.translatedRoot
    Elkies28.K28Z026.datum579.exponent Elkies28.K28Z026.datum580.exponent Elkies28.K28Z026.datum581.exponent
    Elkies28.K28Z026.datum579.root Elkies28.K28Z026.datum580.root Elkies28.K28Z026.datum581.root
    73996 73997 73998
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum579 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum579 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum579 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum580 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum580 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum580 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum581 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum581 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum581 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73998, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145998) =
      [(73996, 2), (73997, 2), (73998, 2)])

/-- Fully split scalar CSR row 145999, above 938537. -/
theorem row_145999 : ordinaryPi (FullData.A.row (145999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938537) := ⟨Elkies28.K28Z026.datum582.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145999 : Fin 149155) 938537
    Elkies28.K28Z026.datum582.translatedRoot Elkies28.K28Z026.datum583.translatedRoot Elkies28.K28Z026.datum584.translatedRoot
    Elkies28.K28Z026.datum582.exponent Elkies28.K28Z026.datum583.exponent Elkies28.K28Z026.datum584.exponent
    Elkies28.K28Z026.datum582.root Elkies28.K28Z026.datum583.root Elkies28.K28Z026.datum584.root
    73999 74000 74001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum582 ∈ Elkies28.K28C369.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum582 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum582 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨73999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum583 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum583 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum583 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum584 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum584 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum584 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145999) =
      [(73999, 2), (74000, 2), (74001, 2)])

/-- Fully split scalar CSR row 146000, above 938659. -/
theorem row_146000 : ordinaryPi (FullData.A.row (146000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938659) := ⟨Elkies28.K28Z026.datum591.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146000 : Fin 149155) 938659
    Elkies28.K28Z026.datum591.translatedRoot Elkies28.K28Z026.datum592.translatedRoot Elkies28.K28Z026.datum593.translatedRoot
    Elkies28.K28Z026.datum591.exponent Elkies28.K28Z026.datum592.exponent Elkies28.K28Z026.datum593.exponent
    Elkies28.K28Z026.datum591.root Elkies28.K28Z026.datum592.root Elkies28.K28Z026.datum593.root
    74008 74009 74010
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum591 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum591 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum591 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum592 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum592 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum592 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum593 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum593 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum593 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74010, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146000) =
      [(74008, 2), (74009, 2), (74010, 2)])

/-- Fully split scalar CSR row 146001, above 938831. -/
theorem row_146001 : ordinaryPi (FullData.A.row (146001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938831) := ⟨Elkies28.K28Z026.datum599.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146001 : Fin 149155) 938831
    Elkies28.K28Z026.datum599.translatedRoot Elkies28.K28Z026.datum600.translatedRoot Elkies28.K28Z026.datum601.translatedRoot
    Elkies28.K28Z026.datum599.exponent Elkies28.K28Z026.datum600.exponent Elkies28.K28Z026.datum601.exponent
    Elkies28.K28Z026.datum599.root Elkies28.K28Z026.datum600.root Elkies28.K28Z026.datum601.root
    74016 74017 74018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum599 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum599 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum599 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum600 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum600 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum600 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum601 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum601 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum601 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146001) =
      [(74016, 2), (74017, 2), (74018, 2)])

/-- Fully split scalar CSR row 146002, above 938939. -/
theorem row_146002 : ordinaryPi (FullData.A.row (146002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938939) := ⟨Elkies28.K28Z026.datum605.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146002 : Fin 149155) 938939
    Elkies28.K28Z026.datum605.translatedRoot Elkies28.K28Z026.datum606.translatedRoot Elkies28.K28Z026.datum607.translatedRoot
    Elkies28.K28Z026.datum605.exponent Elkies28.K28Z026.datum606.exponent Elkies28.K28Z026.datum607.exponent
    Elkies28.K28Z026.datum605.root Elkies28.K28Z026.datum606.root Elkies28.K28Z026.datum607.root
    74022 74023 74024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum605 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum605 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum605 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum606 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum606 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum606 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum607 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum607 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146002) =
      [(74022, 2), (74023, 2), (74024, 2)])

/-- Fully split scalar CSR row 146003, above 938963. -/
theorem row_146003 : ordinaryPi (FullData.A.row (146003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938963) := ⟨Elkies28.K28Z026.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146003 : Fin 149155) 938963
    Elkies28.K28Z026.datum610.translatedRoot Elkies28.K28Z026.datum611.translatedRoot Elkies28.K28Z026.datum612.translatedRoot
    Elkies28.K28Z026.datum610.exponent Elkies28.K28Z026.datum611.exponent Elkies28.K28Z026.datum612.exponent
    Elkies28.K28Z026.datum610.root Elkies28.K28Z026.datum611.root Elkies28.K28Z026.datum612.root
    74027 74028 74029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum610 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum610 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum610 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum611 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum611 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum611 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum612 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum612 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum612 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146003) =
      [(74027, 2), (74028, 2), (74029, 2)])

/-- Fully split scalar CSR row 146004, above 938981. -/
theorem row_146004 : ordinaryPi (FullData.A.row (146004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 938981) := ⟨Elkies28.K28Z026.datum614.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146004 : Fin 149155) 938981
    Elkies28.K28Z026.datum614.translatedRoot Elkies28.K28Z026.datum615.translatedRoot Elkies28.K28Z026.datum616.translatedRoot
    Elkies28.K28Z026.datum614.exponent Elkies28.K28Z026.datum615.exponent Elkies28.K28Z026.datum616.exponent
    Elkies28.K28Z026.datum614.root Elkies28.K28Z026.datum615.root Elkies28.K28Z026.datum616.root
    74031 74032 74033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum614 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum614 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum614 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum615 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum615 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum615 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum616 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum616 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum616 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146004) =
      [(74031, 2), (74032, 2), (74033, 2)])

/-- Fully split scalar CSR row 146005, above 939007. -/
theorem row_146005 : ordinaryPi (FullData.A.row (146005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939007) := ⟨Elkies28.K28Z026.datum619.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146005 : Fin 149155) 939007
    Elkies28.K28Z026.datum619.translatedRoot Elkies28.K28Z026.datum620.translatedRoot Elkies28.K28Z026.datum621.translatedRoot
    Elkies28.K28Z026.datum619.exponent Elkies28.K28Z026.datum620.exponent Elkies28.K28Z026.datum621.exponent
    Elkies28.K28Z026.datum619.root Elkies28.K28Z026.datum620.root Elkies28.K28Z026.datum621.root
    74036 74037 74038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum619 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum619 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum619 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum620 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum620 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum620 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum621 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum621 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum621 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146005) =
      [(74036, 2), (74037, 2), (74038, 2)])

/-- Fully split scalar CSR row 146006, above 939109. -/
theorem row_146006 : ordinaryPi (FullData.A.row (146006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939109) := ⟨Elkies28.K28Z026.datum626.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146006 : Fin 149155) 939109
    Elkies28.K28Z026.datum626.translatedRoot Elkies28.K28Z026.datum627.translatedRoot Elkies28.K28Z026.datum628.translatedRoot
    Elkies28.K28Z026.datum626.exponent Elkies28.K28Z026.datum627.exponent Elkies28.K28Z026.datum628.exponent
    Elkies28.K28Z026.datum626.root Elkies28.K28Z026.datum627.root Elkies28.K28Z026.datum628.root
    74043 74044 74045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum626 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum626 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum626 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum627 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum627 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum627 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum628 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum628 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum628 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146006) =
      [(74043, 2), (74044, 2), (74045, 2)])

/-- Fully split scalar CSR row 146007, above 939167. -/
theorem row_146007 : ordinaryPi (FullData.A.row (146007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939167) := ⟨Elkies28.K28Z026.datum632.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146007 : Fin 149155) 939167
    Elkies28.K28Z026.datum632.translatedRoot Elkies28.K28Z026.datum633.translatedRoot Elkies28.K28Z026.datum634.translatedRoot
    Elkies28.K28Z026.datum632.exponent Elkies28.K28Z026.datum633.exponent Elkies28.K28Z026.datum634.exponent
    Elkies28.K28Z026.datum632.root Elkies28.K28Z026.datum633.root Elkies28.K28Z026.datum634.root
    74049 74050 74051
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum632 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum632 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum632 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum633 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum633 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum633 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum634 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum634 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum634 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74051, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146007) =
      [(74049, 2), (74050, 2), (74051, 2)])

/-- Fully split scalar CSR row 146008, above 939181. -/
theorem row_146008 : ordinaryPi (FullData.A.row (146008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939181) := ⟨Elkies28.K28Z026.datum635.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146008 : Fin 149155) 939181
    Elkies28.K28Z026.datum635.translatedRoot Elkies28.K28Z026.datum636.translatedRoot Elkies28.K28Z026.datum637.translatedRoot
    Elkies28.K28Z026.datum635.exponent Elkies28.K28Z026.datum636.exponent Elkies28.K28Z026.datum637.exponent
    Elkies28.K28Z026.datum635.root Elkies28.K28Z026.datum636.root Elkies28.K28Z026.datum637.root
    74052 74053 74054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum635 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum635 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum635 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum636 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum636 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum636 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum637 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum637 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum637 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146008) =
      [(74052, 2), (74053, 2), (74054, 2)])

/-- Fully split scalar CSR row 146009, above 939203. -/
theorem row_146009 : ordinaryPi (FullData.A.row (146009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939203) := ⟨Elkies28.K28Z026.datum638.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146009 : Fin 149155) 939203
    Elkies28.K28Z026.datum638.translatedRoot Elkies28.K28Z026.datum639.translatedRoot Elkies28.K28Z026.datum640.translatedRoot
    Elkies28.K28Z026.datum638.exponent Elkies28.K28Z026.datum639.exponent Elkies28.K28Z026.datum640.exponent
    Elkies28.K28Z026.datum638.root Elkies28.K28Z026.datum639.root Elkies28.K28Z026.datum640.root
    74055 74056 74057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum638 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum638 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum638 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum639 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum639 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum639 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum640 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum640 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum640 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146009) =
      [(74055, 2), (74056, 2), (74057, 2)])

/-- Fully split scalar CSR row 146010, above 939247. -/
theorem row_146010 : ordinaryPi (FullData.A.row (146010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939247) := ⟨Elkies28.K28Z026.datum641.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146010 : Fin 149155) 939247
    Elkies28.K28Z026.datum641.translatedRoot Elkies28.K28Z026.datum642.translatedRoot Elkies28.K28Z026.datum643.translatedRoot
    Elkies28.K28Z026.datum641.exponent Elkies28.K28Z026.datum642.exponent Elkies28.K28Z026.datum643.exponent
    Elkies28.K28Z026.datum641.root Elkies28.K28Z026.datum642.root Elkies28.K28Z026.datum643.root
    74058 74059 74060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum641 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum641 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum641 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum642 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum642 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum642 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum643 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum643 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum643 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146010) =
      [(74058, 2), (74059, 2), (74060, 2)])

/-- Fully split scalar CSR row 146011, above 939287. -/
theorem row_146011 : ordinaryPi (FullData.A.row (146011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939287) := ⟨Elkies28.K28Z026.datum644.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146011 : Fin 149155) 939287
    Elkies28.K28Z026.datum644.translatedRoot Elkies28.K28Z026.datum645.translatedRoot Elkies28.K28Z026.datum646.translatedRoot
    Elkies28.K28Z026.datum644.exponent Elkies28.K28Z026.datum645.exponent Elkies28.K28Z026.datum646.exponent
    Elkies28.K28Z026.datum644.root Elkies28.K28Z026.datum645.root Elkies28.K28Z026.datum646.root
    74061 74062 74063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum644 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum644 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum644 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum645 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum645 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum645 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum646 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum646 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum646 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146011) =
      [(74061, 2), (74062, 2), (74063, 2)])

/-- Fully split scalar CSR row 146012, above 939551. -/
theorem row_146012 : ordinaryPi (FullData.A.row (146012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939551) := ⟨Elkies28.K28Z026.datum659.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146012 : Fin 149155) 939551
    Elkies28.K28Z026.datum659.translatedRoot Elkies28.K28Z026.datum660.translatedRoot Elkies28.K28Z026.datum661.translatedRoot
    Elkies28.K28Z026.datum659.exponent Elkies28.K28Z026.datum660.exponent Elkies28.K28Z026.datum661.exponent
    Elkies28.K28Z026.datum659.root Elkies28.K28Z026.datum660.root Elkies28.K28Z026.datum661.root
    74076 74077 74078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum659 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum659 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum659 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum660 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum660 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum660 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum661 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum661 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum661 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146012) =
      [(74076, 2), (74077, 2), (74078, 2)])

/-- Fully split scalar CSR row 146013, above 939661. -/
theorem row_146013 : ordinaryPi (FullData.A.row (146013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939661) := ⟨Elkies28.K28Z026.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146013 : Fin 149155) 939661
    Elkies28.K28Z026.datum668.translatedRoot Elkies28.K28Z026.datum669.translatedRoot Elkies28.K28Z026.datum670.translatedRoot
    Elkies28.K28Z026.datum668.exponent Elkies28.K28Z026.datum669.exponent Elkies28.K28Z026.datum670.exponent
    Elkies28.K28Z026.datum668.root Elkies28.K28Z026.datum669.root Elkies28.K28Z026.datum670.root
    74085 74086 74087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum668 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum668 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum668 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum669 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum669 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum669 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum670 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum670 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum670 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146013) =
      [(74085, 2), (74086, 2), (74087, 2)])

/-- Fully split scalar CSR row 146014, above 939707. -/
theorem row_146014 : ordinaryPi (FullData.A.row (146014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939707) := ⟨Elkies28.K28Z026.datum671.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146014 : Fin 149155) 939707
    Elkies28.K28Z026.datum671.translatedRoot Elkies28.K28Z026.datum672.translatedRoot Elkies28.K28Z026.datum673.translatedRoot
    Elkies28.K28Z026.datum671.exponent Elkies28.K28Z026.datum672.exponent Elkies28.K28Z026.datum673.exponent
    Elkies28.K28Z026.datum671.root Elkies28.K28Z026.datum672.root Elkies28.K28Z026.datum673.root
    74088 74089 74090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum671 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum671 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum671 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum672 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum672 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum672 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum673 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum673 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum673 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146014) =
      [(74088, 2), (74089, 2), (74090, 2)])

/-- Fully split scalar CSR row 146015, above 939713. -/
theorem row_146015 : ordinaryPi (FullData.A.row (146015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939713) := ⟨Elkies28.K28Z026.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146015 : Fin 149155) 939713
    Elkies28.K28Z026.datum674.translatedRoot Elkies28.K28Z026.datum675.translatedRoot Elkies28.K28Z026.datum676.translatedRoot
    Elkies28.K28Z026.datum674.exponent Elkies28.K28Z026.datum675.exponent Elkies28.K28Z026.datum676.exponent
    Elkies28.K28Z026.datum674.root Elkies28.K28Z026.datum675.root Elkies28.K28Z026.datum676.root
    74091 74092 74093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum674 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum674 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum674 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum675 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum675 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum675 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum676 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum676 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum676 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146015) =
      [(74091, 2), (74092, 2), (74093, 2)])

/-- Fully split scalar CSR row 146016, above 939769. -/
theorem row_146016 : ordinaryPi (FullData.A.row (146016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939769) := ⟨Elkies28.K28Z026.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146016 : Fin 149155) 939769
    Elkies28.K28Z026.datum680.translatedRoot Elkies28.K28Z026.datum681.translatedRoot Elkies28.K28Z026.datum682.translatedRoot
    Elkies28.K28Z026.datum680.exponent Elkies28.K28Z026.datum681.exponent Elkies28.K28Z026.datum682.exponent
    Elkies28.K28Z026.datum680.root Elkies28.K28Z026.datum681.root Elkies28.K28Z026.datum682.root
    74097 74098 74099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum680 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum680 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum680 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum681 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum681 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum681 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum682 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum682 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum682 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146016) =
      [(74097, 2), (74098, 2), (74099, 2)])

/-- Fully split scalar CSR row 146017, above 939773. -/
theorem row_146017 : ordinaryPi (FullData.A.row (146017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939773) := ⟨Elkies28.K28Z026.datum683.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146017 : Fin 149155) 939773
    Elkies28.K28Z026.datum683.translatedRoot Elkies28.K28Z026.datum684.translatedRoot Elkies28.K28Z026.datum685.translatedRoot
    Elkies28.K28Z026.datum683.exponent Elkies28.K28Z026.datum684.exponent Elkies28.K28Z026.datum685.exponent
    Elkies28.K28Z026.datum683.root Elkies28.K28Z026.datum684.root Elkies28.K28Z026.datum685.root
    74100 74101 74102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum683 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum683 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum683 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum684 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum684 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum684 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum685 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum685 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum685 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146017) =
      [(74100, 2), (74101, 2), (74102, 2)])

/-- Fully split scalar CSR row 146018, above 939791. -/
theorem row_146018 : ordinaryPi (FullData.A.row (146018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939791) := ⟨Elkies28.K28Z026.datum686.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146018 : Fin 149155) 939791
    Elkies28.K28Z026.datum686.translatedRoot Elkies28.K28Z026.datum687.translatedRoot Elkies28.K28Z026.datum688.translatedRoot
    Elkies28.K28Z026.datum686.exponent Elkies28.K28Z026.datum687.exponent Elkies28.K28Z026.datum688.exponent
    Elkies28.K28Z026.datum686.root Elkies28.K28Z026.datum687.root Elkies28.K28Z026.datum688.root
    74103 74104 74105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum686 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum686 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum686 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum687 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum687 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum687 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum688 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum688 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum688 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146018) =
      [(74103, 2), (74104, 2), (74105, 2)])

/-- Fully split scalar CSR row 146019, above 939823. -/
theorem row_146019 : ordinaryPi (FullData.A.row (146019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939823) := ⟨Elkies28.K28Z026.datum690.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146019 : Fin 149155) 939823
    Elkies28.K28Z026.datum690.translatedRoot Elkies28.K28Z026.datum691.translatedRoot Elkies28.K28Z026.datum692.translatedRoot
    Elkies28.K28Z026.datum690.exponent Elkies28.K28Z026.datum691.exponent Elkies28.K28Z026.datum692.exponent
    Elkies28.K28Z026.datum690.root Elkies28.K28Z026.datum691.root Elkies28.K28Z026.datum692.root
    74107 74108 74109
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum690 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum690 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum690 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum691 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum691 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum691 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum692 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum692 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum692 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74109, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146019) =
      [(74107, 2), (74108, 2), (74109, 2)])

/-- Fully split scalar CSR row 146020, above 939847. -/
theorem row_146020 : ordinaryPi (FullData.A.row (146020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939847) := ⟨Elkies28.K28Z026.datum693.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146020 : Fin 149155) 939847
    Elkies28.K28Z026.datum693.translatedRoot Elkies28.K28Z026.datum694.translatedRoot Elkies28.K28Z026.datum695.translatedRoot
    Elkies28.K28Z026.datum693.exponent Elkies28.K28Z026.datum694.exponent Elkies28.K28Z026.datum695.exponent
    Elkies28.K28Z026.datum693.root Elkies28.K28Z026.datum694.root Elkies28.K28Z026.datum695.root
    74110 74111 74112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum693 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum693 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum693 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum694 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum694 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum694 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum695 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum695 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum695 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146020) =
      [(74110, 2), (74111, 2), (74112, 2)])

/-- Fully split scalar CSR row 146021, above 939871. -/
theorem row_146021 : ordinaryPi (FullData.A.row (146021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939871) := ⟨Elkies28.K28Z026.datum697.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146021 : Fin 149155) 939871
    Elkies28.K28Z026.datum697.translatedRoot Elkies28.K28Z026.datum698.translatedRoot Elkies28.K28Z026.datum699.translatedRoot
    Elkies28.K28Z026.datum697.exponent Elkies28.K28Z026.datum698.exponent Elkies28.K28Z026.datum699.exponent
    Elkies28.K28Z026.datum697.root Elkies28.K28Z026.datum698.root Elkies28.K28Z026.datum699.root
    74114 74115 74116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum697 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum697 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum697 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum698 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum698 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum698 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum699 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum699 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum699 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146021) =
      [(74114, 2), (74115, 2), (74116, 2)])

/-- Fully split scalar CSR row 146022, above 939881. -/
theorem row_146022 : ordinaryPi (FullData.A.row (146022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939881) := ⟨Elkies28.K28Z026.datum700.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146022 : Fin 149155) 939881
    Elkies28.K28Z026.datum700.translatedRoot Elkies28.K28Z026.datum701.translatedRoot Elkies28.K28Z026.datum702.translatedRoot
    Elkies28.K28Z026.datum700.exponent Elkies28.K28Z026.datum701.exponent Elkies28.K28Z026.datum702.exponent
    Elkies28.K28Z026.datum700.root Elkies28.K28Z026.datum701.root Elkies28.K28Z026.datum702.root
    74117 74118 74119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum700 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum700 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum700 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum701 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum701 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum701 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum702 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum702 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum702 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146022) =
      [(74117, 2), (74118, 2), (74119, 2)])

/-- Fully split scalar CSR row 146023, above 939971. -/
theorem row_146023 : ordinaryPi (FullData.A.row (146023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939971) := ⟨Elkies28.K28Z026.datum706.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146023 : Fin 149155) 939971
    Elkies28.K28Z026.datum706.translatedRoot Elkies28.K28Z026.datum707.translatedRoot Elkies28.K28Z026.datum708.translatedRoot
    Elkies28.K28Z026.datum706.exponent Elkies28.K28Z026.datum707.exponent Elkies28.K28Z026.datum708.exponent
    Elkies28.K28Z026.datum706.root Elkies28.K28Z026.datum707.root Elkies28.K28Z026.datum708.root
    74123 74124 74125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum706 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum706 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum706 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum707 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum707 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum707 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum708 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum708 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum708 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146023) =
      [(74123, 2), (74124, 2), (74125, 2)])

/-- Fully split scalar CSR row 146024, above 939973. -/
theorem row_146024 : ordinaryPi (FullData.A.row (146024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939973) := ⟨Elkies28.K28Z026.datum709.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146024 : Fin 149155) 939973
    Elkies28.K28Z026.datum709.translatedRoot Elkies28.K28Z026.datum710.translatedRoot Elkies28.K28Z026.datum711.translatedRoot
    Elkies28.K28Z026.datum709.exponent Elkies28.K28Z026.datum710.exponent Elkies28.K28Z026.datum711.exponent
    Elkies28.K28Z026.datum709.root Elkies28.K28Z026.datum710.root Elkies28.K28Z026.datum711.root
    74126 74127 74128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum709 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum709 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum709 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum710 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum710 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum710 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum711 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum711 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum711 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146024) =
      [(74126, 2), (74127, 2), (74128, 2)])

/-- Fully split scalar CSR row 146025, above 939997. -/
theorem row_146025 : ordinaryPi (FullData.A.row (146025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 939997) := ⟨Elkies28.K28Z026.datum712.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146025 : Fin 149155) 939997
    Elkies28.K28Z026.datum712.translatedRoot Elkies28.K28Z026.datum713.translatedRoot Elkies28.K28Z026.datum714.translatedRoot
    Elkies28.K28Z026.datum712.exponent Elkies28.K28Z026.datum713.exponent Elkies28.K28Z026.datum714.exponent
    Elkies28.K28Z026.datum712.root Elkies28.K28Z026.datum713.root Elkies28.K28Z026.datum714.root
    74129 74130 74131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum712 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum712 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum712 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum713 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum713 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum713 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum714 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum714 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum714 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146025) =
      [(74129, 2), (74130, 2), (74131, 2)])

/-- Fully split scalar CSR row 146026, above 940073. -/
theorem row_146026 : ordinaryPi (FullData.A.row (146026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 940073) := ⟨Elkies28.K28Z026.datum718.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146026 : Fin 149155) 940073
    Elkies28.K28Z026.datum718.translatedRoot Elkies28.K28Z026.datum719.translatedRoot Elkies28.K28Z026.datum720.translatedRoot
    Elkies28.K28Z026.datum718.exponent Elkies28.K28Z026.datum719.exponent Elkies28.K28Z026.datum720.exponent
    Elkies28.K28Z026.datum718.root Elkies28.K28Z026.datum719.root Elkies28.K28Z026.datum720.root
    74135 74136 74137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum718 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum718 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum718 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum719 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum719 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum719 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum720 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum720 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum720 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146026) =
      [(74135, 2), (74136, 2), (74137, 2)])

/-- Fully split scalar CSR row 146027, above 940157. -/
theorem row_146027 : ordinaryPi (FullData.A.row (146027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 940157) := ⟨Elkies28.K28Z026.datum723.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146027 : Fin 149155) 940157
    Elkies28.K28Z026.datum723.translatedRoot Elkies28.K28Z026.datum724.translatedRoot Elkies28.K28Z026.datum725.translatedRoot
    Elkies28.K28Z026.datum723.exponent Elkies28.K28Z026.datum724.exponent Elkies28.K28Z026.datum725.exponent
    Elkies28.K28Z026.datum723.root Elkies28.K28Z026.datum724.root Elkies28.K28Z026.datum725.root
    74140 74141 74142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum723 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum723 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum723 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum724 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum724 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum724 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum725 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum725 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum725 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146027) =
      [(74140, 2), (74141, 2), (74142, 2)])

/-- Fully split scalar CSR row 146028, above 940319. -/
theorem row_146028 : ordinaryPi (FullData.A.row (146028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 940319) := ⟨Elkies28.K28Z026.datum732.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146028 : Fin 149155) 940319
    Elkies28.K28Z026.datum732.translatedRoot Elkies28.K28Z026.datum733.translatedRoot Elkies28.K28Z026.datum734.translatedRoot
    Elkies28.K28Z026.datum732.exponent Elkies28.K28Z026.datum733.exponent Elkies28.K28Z026.datum734.exponent
    Elkies28.K28Z026.datum732.root Elkies28.K28Z026.datum733.root Elkies28.K28Z026.datum734.root
    74149 74150 74151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum732 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum732 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum732 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum733 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum733 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum733 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum734 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum734 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum734 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146028) =
      [(74149, 2), (74150, 2), (74151, 2)])

/-- Fully split scalar CSR row 146029, above 940361. -/
theorem row_146029 : ordinaryPi (FullData.A.row (146029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 940361) := ⟨Elkies28.K28Z026.datum736.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146029 : Fin 149155) 940361
    Elkies28.K28Z026.datum736.translatedRoot Elkies28.K28Z026.datum737.translatedRoot Elkies28.K28Z026.datum738.translatedRoot
    Elkies28.K28Z026.datum736.exponent Elkies28.K28Z026.datum737.exponent Elkies28.K28Z026.datum738.exponent
    Elkies28.K28Z026.datum736.root Elkies28.K28Z026.datum737.root Elkies28.K28Z026.datum738.root
    74153 74154 74155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum736 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum736 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum736 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum737 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum737 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum737 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum738 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum738 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum738 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146029) =
      [(74153, 2), (74154, 2), (74155, 2)])

/-- Fully split scalar CSR row 146030, above 940543. -/
theorem row_146030 : ordinaryPi (FullData.A.row (146030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 940543) := ⟨Elkies28.K28Z026.datum747.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146030 : Fin 149155) 940543
    Elkies28.K28Z026.datum747.translatedRoot Elkies28.K28Z026.datum748.translatedRoot Elkies28.K28Z026.datum749.translatedRoot
    Elkies28.K28Z026.datum747.exponent Elkies28.K28Z026.datum748.exponent Elkies28.K28Z026.datum749.exponent
    Elkies28.K28Z026.datum747.root Elkies28.K28Z026.datum748.root Elkies28.K28Z026.datum749.root
    74164 74165 74166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum747 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum747 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum747 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum748 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum748 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum748 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum749 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum749 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum749 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146030) =
      [(74164, 2), (74165, 2), (74166, 2)])

/-- Fully split scalar CSR row 146031, above 940547. -/
theorem row_146031 : ordinaryPi (FullData.A.row (146031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 940547) := ⟨Elkies28.K28Z026.datum750.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146031 : Fin 149155) 940547
    Elkies28.K28Z026.datum750.translatedRoot Elkies28.K28Z026.datum751.translatedRoot Elkies28.K28Z026.datum752.translatedRoot
    Elkies28.K28Z026.datum750.exponent Elkies28.K28Z026.datum751.exponent Elkies28.K28Z026.datum752.exponent
    Elkies28.K28Z026.datum750.root Elkies28.K28Z026.datum751.root Elkies28.K28Z026.datum752.root
    74167 74168 74169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum750 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum750 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum750 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum751 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum751 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum751 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum752 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum752 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum752 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146031) =
      [(74167, 2), (74168, 2), (74169, 2)])

/-- Fully split scalar CSR row 146032, above 940607. -/
theorem row_146032 : ordinaryPi (FullData.A.row (146032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 940607) := ⟨Elkies28.K28Z026.datum754.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146032 : Fin 149155) 940607
    Elkies28.K28Z026.datum754.translatedRoot Elkies28.K28Z026.datum755.translatedRoot Elkies28.K28Z026.datum756.translatedRoot
    Elkies28.K28Z026.datum754.exponent Elkies28.K28Z026.datum755.exponent Elkies28.K28Z026.datum756.exponent
    Elkies28.K28Z026.datum754.root Elkies28.K28Z026.datum755.root Elkies28.K28Z026.datum756.root
    74171 74172 74173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum754 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum754 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum754 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum755 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum755 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum755 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum756 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum756 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum756 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146032) =
      [(74171, 2), (74172, 2), (74173, 2)])

/-- Fully split scalar CSR row 146033, above 940649. -/
theorem row_146033 : ordinaryPi (FullData.A.row (146033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 940649) := ⟨Elkies28.K28Z026.datum758.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146033 : Fin 149155) 940649
    Elkies28.K28Z026.datum758.translatedRoot Elkies28.K28Z026.datum759.translatedRoot Elkies28.K28Z026.datum760.translatedRoot
    Elkies28.K28Z026.datum758.exponent Elkies28.K28Z026.datum759.exponent Elkies28.K28Z026.datum760.exponent
    Elkies28.K28Z026.datum758.root Elkies28.K28Z026.datum759.root Elkies28.K28Z026.datum760.root
    74175 74176 74177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum758 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum758 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum758 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum759 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum759 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum759 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum760 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum760 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum760 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146033) =
      [(74175, 2), (74176, 2), (74177, 2)])

/-- Fully split scalar CSR row 146034, above 940817. -/
theorem row_146034 : ordinaryPi (FullData.A.row (146034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 940817) := ⟨Elkies28.K28Z026.datum769.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146034 : Fin 149155) 940817
    Elkies28.K28Z026.datum769.translatedRoot Elkies28.K28Z026.datum770.translatedRoot Elkies28.K28Z026.datum771.translatedRoot
    Elkies28.K28Z026.datum769.exponent Elkies28.K28Z026.datum770.exponent Elkies28.K28Z026.datum771.exponent
    Elkies28.K28Z026.datum769.root Elkies28.K28Z026.datum770.root Elkies28.K28Z026.datum771.root
    74186 74187 74188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum769 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum769 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum769 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum770 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum770 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum770 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum771 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum771 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum771 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146034) =
      [(74186, 2), (74187, 2), (74188, 2)])

/-- Fully split scalar CSR row 146035, above 940921. -/
theorem row_146035 : ordinaryPi (FullData.A.row (146035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 940921) := ⟨Elkies28.K28Z026.datum774.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146035 : Fin 149155) 940921
    Elkies28.K28Z026.datum774.translatedRoot Elkies28.K28Z026.datum775.translatedRoot Elkies28.K28Z026.datum776.translatedRoot
    Elkies28.K28Z026.datum774.exponent Elkies28.K28Z026.datum775.exponent Elkies28.K28Z026.datum776.exponent
    Elkies28.K28Z026.datum774.root Elkies28.K28Z026.datum775.root Elkies28.K28Z026.datum776.root
    74191 74192 74193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum774 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum774 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum774 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum775 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum775 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum775 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum776 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum776 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum776 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146035) =
      [(74191, 2), (74192, 2), (74193, 2)])

/-- Fully split scalar CSR row 146036, above 940931. -/
theorem row_146036 : ordinaryPi (FullData.A.row (146036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 940931) := ⟨Elkies28.K28Z026.datum777.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146036 : Fin 149155) 940931
    Elkies28.K28Z026.datum777.translatedRoot Elkies28.K28Z026.datum778.translatedRoot Elkies28.K28Z026.datum779.translatedRoot
    Elkies28.K28Z026.datum777.exponent Elkies28.K28Z026.datum778.exponent Elkies28.K28Z026.datum779.exponent
    Elkies28.K28Z026.datum777.root Elkies28.K28Z026.datum778.root Elkies28.K28Z026.datum779.root
    74194 74195 74196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum777 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum777 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum777 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum778 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum778 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum778 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum779 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum779 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum779 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146036) =
      [(74194, 2), (74195, 2), (74196, 2)])

/-- Fully split scalar CSR row 146037, above 941011. -/
theorem row_146037 : ordinaryPi (FullData.A.row (146037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941011) := ⟨Elkies28.K28Z026.datum782.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146037 : Fin 149155) 941011
    Elkies28.K28Z026.datum782.translatedRoot Elkies28.K28Z026.datum783.translatedRoot Elkies28.K28Z026.datum784.translatedRoot
    Elkies28.K28Z026.datum782.exponent Elkies28.K28Z026.datum783.exponent Elkies28.K28Z026.datum784.exponent
    Elkies28.K28Z026.datum782.root Elkies28.K28Z026.datum783.root Elkies28.K28Z026.datum784.root
    74199 74200 74201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum782 ∈ Elkies28.K28C370.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum782 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum782 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum783 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum783 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum783 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum784 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum784 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum784 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146037) =
      [(74199, 2), (74200, 2), (74201, 2)])

/-- Fully split scalar CSR row 146038, above 941123. -/
theorem row_146038 : ordinaryPi (FullData.A.row (146038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941123) := ⟨Elkies28.K28Z026.datum789.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146038 : Fin 149155) 941123
    Elkies28.K28Z026.datum789.translatedRoot Elkies28.K28Z026.datum790.translatedRoot Elkies28.K28Z026.datum791.translatedRoot
    Elkies28.K28Z026.datum789.exponent Elkies28.K28Z026.datum790.exponent Elkies28.K28Z026.datum791.exponent
    Elkies28.K28Z026.datum789.root Elkies28.K28Z026.datum790.root Elkies28.K28Z026.datum791.root
    74206 74207 74208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum789 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum789 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum789 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum790 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum790 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum790 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum791 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum791 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum791 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146038) =
      [(74206, 2), (74207, 2), (74208, 2)])

/-- Fully split scalar CSR row 146039, above 941209. -/
theorem row_146039 : ordinaryPi (FullData.A.row (146039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941209) := ⟨Elkies28.K28Z026.datum795.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146039 : Fin 149155) 941209
    Elkies28.K28Z026.datum795.translatedRoot Elkies28.K28Z026.datum796.translatedRoot Elkies28.K28Z026.datum797.translatedRoot
    Elkies28.K28Z026.datum795.exponent Elkies28.K28Z026.datum796.exponent Elkies28.K28Z026.datum797.exponent
    Elkies28.K28Z026.datum795.root Elkies28.K28Z026.datum796.root Elkies28.K28Z026.datum797.root
    74212 74213 74214
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum795 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum795 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum795 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum796 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum796 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum796 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum797 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum797 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum797 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74214, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146039) =
      [(74212, 2), (74213, 2), (74214, 2)])

/-- Fully split scalar CSR row 146040, above 941263. -/
theorem row_146040 : ordinaryPi (FullData.A.row (146040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941263) := ⟨Elkies28.K28Z026.datum799.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146040 : Fin 149155) 941263
    Elkies28.K28Z026.datum799.translatedRoot Elkies28.K28Z026.datum800.translatedRoot Elkies28.K28Z026.datum801.translatedRoot
    Elkies28.K28Z026.datum799.exponent Elkies28.K28Z026.datum800.exponent Elkies28.K28Z026.datum801.exponent
    Elkies28.K28Z026.datum799.root Elkies28.K28Z026.datum800.root Elkies28.K28Z026.datum801.root
    74216 74217 74218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum799 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum799 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum799 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum800 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum800 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum800 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum801 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum801 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum801 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146040) =
      [(74216, 2), (74217, 2), (74218, 2)])

/-- Fully split scalar CSR row 146041, above 941267. -/
theorem row_146041 : ordinaryPi (FullData.A.row (146041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941267) := ⟨Elkies28.K28Z026.datum802.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146041 : Fin 149155) 941267
    Elkies28.K28Z026.datum802.translatedRoot Elkies28.K28Z026.datum803.translatedRoot Elkies28.K28Z026.datum804.translatedRoot
    Elkies28.K28Z026.datum802.exponent Elkies28.K28Z026.datum803.exponent Elkies28.K28Z026.datum804.exponent
    Elkies28.K28Z026.datum802.root Elkies28.K28Z026.datum803.root Elkies28.K28Z026.datum804.root
    74219 74220 74221
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum802 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum802 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum802 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum803 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum803 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum803 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum804 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum804 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum804 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74221, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146041) =
      [(74219, 2), (74220, 2), (74221, 2)])

/-- Fully split scalar CSR row 146042, above 941453. -/
theorem row_146042 : ordinaryPi (FullData.A.row (146042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941453) := ⟨Elkies28.K28Z026.datum809.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146042 : Fin 149155) 941453
    Elkies28.K28Z026.datum809.translatedRoot Elkies28.K28Z026.datum810.translatedRoot Elkies28.K28Z026.datum811.translatedRoot
    Elkies28.K28Z026.datum809.exponent Elkies28.K28Z026.datum810.exponent Elkies28.K28Z026.datum811.exponent
    Elkies28.K28Z026.datum809.root Elkies28.K28Z026.datum810.root Elkies28.K28Z026.datum811.root
    74226 74227 74228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum809 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum809 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum809 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum810 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum810 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum810 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum811 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum811 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum811 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146042) =
      [(74226, 2), (74227, 2), (74228, 2)])

/-- Fully split scalar CSR row 146043, above 941489. -/
theorem row_146043 : ordinaryPi (FullData.A.row (146043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941489) := ⟨Elkies28.K28Z026.datum815.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146043 : Fin 149155) 941489
    Elkies28.K28Z026.datum815.translatedRoot Elkies28.K28Z026.datum816.translatedRoot Elkies28.K28Z026.datum817.translatedRoot
    Elkies28.K28Z026.datum815.exponent Elkies28.K28Z026.datum816.exponent Elkies28.K28Z026.datum817.exponent
    Elkies28.K28Z026.datum815.root Elkies28.K28Z026.datum816.root Elkies28.K28Z026.datum817.root
    74232 74233 74234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum815 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum815 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum815 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum816 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum816 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum816 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum817 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum817 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum817 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146043) =
      [(74232, 2), (74233, 2), (74234, 2)])

/-- Fully split scalar CSR row 146044, above 941593. -/
theorem row_146044 : ordinaryPi (FullData.A.row (146044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941593) := ⟨Elkies28.K28Z026.datum826.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146044 : Fin 149155) 941593
    Elkies28.K28Z026.datum826.translatedRoot Elkies28.K28Z026.datum827.translatedRoot Elkies28.K28Z026.datum828.translatedRoot
    Elkies28.K28Z026.datum826.exponent Elkies28.K28Z026.datum827.exponent Elkies28.K28Z026.datum828.exponent
    Elkies28.K28Z026.datum826.root Elkies28.K28Z026.datum827.root Elkies28.K28Z026.datum828.root
    74243 74244 74245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum826 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum826 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum826 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum827 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum827 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum827 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum828 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum828 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum828 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146044) =
      [(74243, 2), (74244, 2), (74245, 2)])

/-- Fully split scalar CSR row 146045, above 941671. -/
theorem row_146045 : ordinaryPi (FullData.A.row (146045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941671) := ⟨Elkies28.K28Z026.datum831.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146045 : Fin 149155) 941671
    Elkies28.K28Z026.datum831.translatedRoot Elkies28.K28Z026.datum832.translatedRoot Elkies28.K28Z026.datum833.translatedRoot
    Elkies28.K28Z026.datum831.exponent Elkies28.K28Z026.datum832.exponent Elkies28.K28Z026.datum833.exponent
    Elkies28.K28Z026.datum831.root Elkies28.K28Z026.datum832.root Elkies28.K28Z026.datum833.root
    74248 74249 74250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum831 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum831 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum831 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum832 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum832 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum832 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum833 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum833 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum833 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146045) =
      [(74248, 2), (74249, 2), (74250, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
