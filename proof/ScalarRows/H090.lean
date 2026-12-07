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
/-- Fully split scalar CSR row 142646, above 668989. -/
theorem row_142646 : ordinaryPi (FullData.A.row (142646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 668989) := ⟨Elkies28.K28Z006.datum625.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142646 : Fin 149155) 668989
    Elkies28.K28Z006.datum625.translatedRoot Elkies28.K28Z006.datum626.translatedRoot Elkies28.K28Z006.datum627.translatedRoot
    Elkies28.K28Z006.datum625.exponent Elkies28.K28Z006.datum626.exponent Elkies28.K28Z006.datum627.exponent
    Elkies28.K28Z006.datum625.root Elkies28.K28Z006.datum626.root Elkies28.K28Z006.datum627.root
    54042 54043 54044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum625 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum625 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum625 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum626 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum626 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum626 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum627 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum627 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum627 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142646) =
      [(54042, 2), (54043, 2), (54044, 2)])

/-- Fully split scalar CSR row 142647, above 669023. -/
theorem row_142647 : ordinaryPi (FullData.A.row (142647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669023) := ⟨Elkies28.K28Z006.datum629.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142647 : Fin 149155) 669023
    Elkies28.K28Z006.datum629.translatedRoot Elkies28.K28Z006.datum630.translatedRoot Elkies28.K28Z006.datum631.translatedRoot
    Elkies28.K28Z006.datum629.exponent Elkies28.K28Z006.datum630.exponent Elkies28.K28Z006.datum631.exponent
    Elkies28.K28Z006.datum629.root Elkies28.K28Z006.datum630.root Elkies28.K28Z006.datum631.root
    54046 54047 54048
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum629 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum629 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum629 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum630 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum630 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum630 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum631 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum631 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum631 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54048, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142647) =
      [(54046, 2), (54047, 2), (54048, 2)])

/-- Fully split scalar CSR row 142648, above 669121. -/
theorem row_142648 : ordinaryPi (FullData.A.row (142648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669121) := ⟨Elkies28.K28Z006.datum635.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142648 : Fin 149155) 669121
    Elkies28.K28Z006.datum635.translatedRoot Elkies28.K28Z006.datum636.translatedRoot Elkies28.K28Z006.datum637.translatedRoot
    Elkies28.K28Z006.datum635.exponent Elkies28.K28Z006.datum636.exponent Elkies28.K28Z006.datum637.exponent
    Elkies28.K28Z006.datum635.root Elkies28.K28Z006.datum636.root Elkies28.K28Z006.datum637.root
    54052 54053 54054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum635 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum635 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum635 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum636 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum636 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum636 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum637 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum637 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum637 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142648) =
      [(54052, 2), (54053, 2), (54054, 2)])

/-- Fully split scalar CSR row 142649, above 669329. -/
theorem row_142649 : ordinaryPi (FullData.A.row (142649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669329) := ⟨Elkies28.K28Z006.datum647.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142649 : Fin 149155) 669329
    Elkies28.K28Z006.datum647.translatedRoot Elkies28.K28Z006.datum648.translatedRoot Elkies28.K28Z006.datum649.translatedRoot
    Elkies28.K28Z006.datum647.exponent Elkies28.K28Z006.datum648.exponent Elkies28.K28Z006.datum649.exponent
    Elkies28.K28Z006.datum647.root Elkies28.K28Z006.datum648.root Elkies28.K28Z006.datum649.root
    54064 54065 54066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum647 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum647 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum647 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum648 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum648 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum648 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum649 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum649 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum649 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142649) =
      [(54064, 2), (54065, 2), (54066, 2)])

/-- Fully split scalar CSR row 142650, above 669359. -/
theorem row_142650 : ordinaryPi (FullData.A.row (142650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669359) := ⟨Elkies28.K28Z006.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142650 : Fin 149155) 669359
    Elkies28.K28Z006.datum650.translatedRoot Elkies28.K28Z006.datum651.translatedRoot Elkies28.K28Z006.datum652.translatedRoot
    Elkies28.K28Z006.datum650.exponent Elkies28.K28Z006.datum651.exponent Elkies28.K28Z006.datum652.exponent
    Elkies28.K28Z006.datum650.root Elkies28.K28Z006.datum651.root Elkies28.K28Z006.datum652.root
    54067 54068 54069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum650 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum650 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum650 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum651 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum651 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum651 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum652 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum652 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum652 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142650) =
      [(54067, 2), (54068, 2), (54069, 2)])

/-- Fully split scalar CSR row 142651, above 669419. -/
theorem row_142651 : ordinaryPi (FullData.A.row (142651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669419) := ⟨Elkies28.K28Z006.datum657.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142651 : Fin 149155) 669419
    Elkies28.K28Z006.datum657.translatedRoot Elkies28.K28Z006.datum658.translatedRoot Elkies28.K28Z006.datum659.translatedRoot
    Elkies28.K28Z006.datum657.exponent Elkies28.K28Z006.datum658.exponent Elkies28.K28Z006.datum659.exponent
    Elkies28.K28Z006.datum657.root Elkies28.K28Z006.datum658.root Elkies28.K28Z006.datum659.root
    54074 54075 54076
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum657 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum657 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum657 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum658 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum658 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum658 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum659 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum659 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum659 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54076, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142651) =
      [(54074, 2), (54075, 2), (54076, 2)])

/-- Fully split scalar CSR row 142652, above 669437. -/
theorem row_142652 : ordinaryPi (FullData.A.row (142652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669437) := ⟨Elkies28.K28Z006.datum661.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142652 : Fin 149155) 669437
    Elkies28.K28Z006.datum661.translatedRoot Elkies28.K28Z006.datum662.translatedRoot Elkies28.K28Z006.datum663.translatedRoot
    Elkies28.K28Z006.datum661.exponent Elkies28.K28Z006.datum662.exponent Elkies28.K28Z006.datum663.exponent
    Elkies28.K28Z006.datum661.root Elkies28.K28Z006.datum662.root Elkies28.K28Z006.datum663.root
    54078 54079 54080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum661 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum661 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum661 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum662 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum662 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum662 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum663 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum663 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum663 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142652) =
      [(54078, 2), (54079, 2), (54080, 2)])

/-- Fully split scalar CSR row 142653, above 669577. -/
theorem row_142653 : ordinaryPi (FullData.A.row (142653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669577) := ⟨Elkies28.K28Z006.datum669.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142653 : Fin 149155) 669577
    Elkies28.K28Z006.datum669.translatedRoot Elkies28.K28Z006.datum670.translatedRoot Elkies28.K28Z006.datum671.translatedRoot
    Elkies28.K28Z006.datum669.exponent Elkies28.K28Z006.datum670.exponent Elkies28.K28Z006.datum671.exponent
    Elkies28.K28Z006.datum669.root Elkies28.K28Z006.datum670.root Elkies28.K28Z006.datum671.root
    54086 54087 54088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum669 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum669 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum669 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum670 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum670 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum670 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum671 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum671 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum671 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142653) =
      [(54086, 2), (54087, 2), (54088, 2)])

/-- Fully split scalar CSR row 142654, above 669659. -/
theorem row_142654 : ordinaryPi (FullData.A.row (142654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669659) := ⟨Elkies28.K28Z006.datum675.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142654 : Fin 149155) 669659
    Elkies28.K28Z006.datum675.translatedRoot Elkies28.K28Z006.datum676.translatedRoot Elkies28.K28Z006.datum677.translatedRoot
    Elkies28.K28Z006.datum675.exponent Elkies28.K28Z006.datum676.exponent Elkies28.K28Z006.datum677.exponent
    Elkies28.K28Z006.datum675.root Elkies28.K28Z006.datum676.root Elkies28.K28Z006.datum677.root
    54092 54093 54094
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum675 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum675 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum675 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum676 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum676 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum676 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum677 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum677 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum677 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54094, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142654) =
      [(54092, 2), (54093, 2), (54094, 2)])

/-- Fully split scalar CSR row 142655, above 669869. -/
theorem row_142655 : ordinaryPi (FullData.A.row (142655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669869) := ⟨Elkies28.K28Z006.datum690.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142655 : Fin 149155) 669869
    Elkies28.K28Z006.datum690.translatedRoot Elkies28.K28Z006.datum691.translatedRoot Elkies28.K28Z006.datum692.translatedRoot
    Elkies28.K28Z006.datum690.exponent Elkies28.K28Z006.datum691.exponent Elkies28.K28Z006.datum692.exponent
    Elkies28.K28Z006.datum690.root Elkies28.K28Z006.datum691.root Elkies28.K28Z006.datum692.root
    54107 54108 54109
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum690 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum690 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum690 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum691 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum691 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum691 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum692 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum692 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum692 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54109, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142655) =
      [(54107, 2), (54108, 2), (54109, 2)])

/-- Fully split scalar CSR row 142656, above 669901. -/
theorem row_142656 : ordinaryPi (FullData.A.row (142656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669901) := ⟨Elkies28.K28Z006.datum693.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142656 : Fin 149155) 669901
    Elkies28.K28Z006.datum693.translatedRoot Elkies28.K28Z006.datum694.translatedRoot Elkies28.K28Z006.datum695.translatedRoot
    Elkies28.K28Z006.datum693.exponent Elkies28.K28Z006.datum694.exponent Elkies28.K28Z006.datum695.exponent
    Elkies28.K28Z006.datum693.root Elkies28.K28Z006.datum694.root Elkies28.K28Z006.datum695.root
    54110 54111 54112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum693 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum693 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum693 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum694 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum694 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum694 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum695 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum695 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum695 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142656) =
      [(54110, 2), (54111, 2), (54112, 2)])

/-- Fully split scalar CSR row 142657, above 669937. -/
theorem row_142657 : ordinaryPi (FullData.A.row (142657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669937) := ⟨Elkies28.K28Z006.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142657 : Fin 149155) 669937
    Elkies28.K28Z006.datum699.translatedRoot Elkies28.K28Z006.datum700.translatedRoot Elkies28.K28Z006.datum701.translatedRoot
    Elkies28.K28Z006.datum699.exponent Elkies28.K28Z006.datum700.exponent Elkies28.K28Z006.datum701.exponent
    Elkies28.K28Z006.datum699.root Elkies28.K28Z006.datum700.root Elkies28.K28Z006.datum701.root
    54116 54117 54118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum699 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum699 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum699 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum700 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum700 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum700 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum701 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum701 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum701 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142657) =
      [(54116, 2), (54117, 2), (54118, 2)])

/-- Fully split scalar CSR row 142658, above 669943. -/
theorem row_142658 : ordinaryPi (FullData.A.row (142658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 669943) := ⟨Elkies28.K28Z006.datum702.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142658 : Fin 149155) 669943
    Elkies28.K28Z006.datum702.translatedRoot Elkies28.K28Z006.datum703.translatedRoot Elkies28.K28Z006.datum704.translatedRoot
    Elkies28.K28Z006.datum702.exponent Elkies28.K28Z006.datum703.exponent Elkies28.K28Z006.datum704.exponent
    Elkies28.K28Z006.datum702.root Elkies28.K28Z006.datum703.root Elkies28.K28Z006.datum704.root
    54119 54120 54121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum702 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum702 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum702 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum703 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum703 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum703 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum704 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum704 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum704 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142658) =
      [(54119, 2), (54120, 2), (54121, 2)])

/-- Fully split scalar CSR row 142659, above 670001. -/
theorem row_142659 : ordinaryPi (FullData.A.row (142659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 670001) := ⟨Elkies28.K28Z006.datum705.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142659 : Fin 149155) 670001
    Elkies28.K28Z006.datum705.translatedRoot Elkies28.K28Z006.datum706.translatedRoot Elkies28.K28Z006.datum707.translatedRoot
    Elkies28.K28Z006.datum705.exponent Elkies28.K28Z006.datum706.exponent Elkies28.K28Z006.datum707.exponent
    Elkies28.K28Z006.datum705.root Elkies28.K28Z006.datum706.root Elkies28.K28Z006.datum707.root
    54122 54123 54124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum705 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum705 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum705 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum706 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum706 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum706 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum707 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum707 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum707 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142659) =
      [(54122, 2), (54123, 2), (54124, 2)])

/-- Fully split scalar CSR row 142660, above 670031. -/
theorem row_142660 : ordinaryPi (FullData.A.row (142660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 670031) := ⟨Elkies28.K28Z006.datum708.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142660 : Fin 149155) 670031
    Elkies28.K28Z006.datum708.translatedRoot Elkies28.K28Z006.datum709.translatedRoot Elkies28.K28Z006.datum710.translatedRoot
    Elkies28.K28Z006.datum708.exponent Elkies28.K28Z006.datum709.exponent Elkies28.K28Z006.datum710.exponent
    Elkies28.K28Z006.datum708.root Elkies28.K28Z006.datum709.root Elkies28.K28Z006.datum710.root
    54125 54126 54127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum708 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum708 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum708 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum709 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum709 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum709 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum710 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum710 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum710 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142660) =
      [(54125, 2), (54126, 2), (54127, 2)])

/-- Fully split scalar CSR row 142661, above 670231. -/
theorem row_142661 : ordinaryPi (FullData.A.row (142661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 670231) := ⟨Elkies28.K28Z006.datum722.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142661 : Fin 149155) 670231
    Elkies28.K28Z006.datum722.translatedRoot Elkies28.K28Z006.datum723.translatedRoot Elkies28.K28Z006.datum724.translatedRoot
    Elkies28.K28Z006.datum722.exponent Elkies28.K28Z006.datum723.exponent Elkies28.K28Z006.datum724.exponent
    Elkies28.K28Z006.datum722.root Elkies28.K28Z006.datum723.root Elkies28.K28Z006.datum724.root
    54139 54140 54141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum722 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum722 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum722 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum723 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum723 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum723 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum724 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum724 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum724 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142661) =
      [(54139, 2), (54140, 2), (54141, 2)])

/-- Fully split scalar CSR row 142662, above 670379. -/
theorem row_142662 : ordinaryPi (FullData.A.row (142662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 670379) := ⟨Elkies28.K28Z006.datum733.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142662 : Fin 149155) 670379
    Elkies28.K28Z006.datum733.translatedRoot Elkies28.K28Z006.datum734.translatedRoot Elkies28.K28Z006.datum735.translatedRoot
    Elkies28.K28Z006.datum733.exponent Elkies28.K28Z006.datum734.exponent Elkies28.K28Z006.datum735.exponent
    Elkies28.K28Z006.datum733.root Elkies28.K28Z006.datum734.root Elkies28.K28Z006.datum735.root
    54150 54151 54152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum733 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum733 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum733 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum734 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum734 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum734 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum735 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum735 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum735 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142662) =
      [(54150, 2), (54151, 2), (54152, 2)])

/-- Fully split scalar CSR row 142663, above 670541. -/
theorem row_142663 : ordinaryPi (FullData.A.row (142663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 670541) := ⟨Elkies28.K28Z006.datum743.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142663 : Fin 149155) 670541
    Elkies28.K28Z006.datum743.translatedRoot Elkies28.K28Z006.datum744.translatedRoot Elkies28.K28Z006.datum745.translatedRoot
    Elkies28.K28Z006.datum743.exponent Elkies28.K28Z006.datum744.exponent Elkies28.K28Z006.datum745.exponent
    Elkies28.K28Z006.datum743.root Elkies28.K28Z006.datum744.root Elkies28.K28Z006.datum745.root
    54160 54161 54162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum743 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum743 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum743 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum744 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum744 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum744 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum745 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum745 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum745 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142663) =
      [(54160, 2), (54161, 2), (54162, 2)])

/-- Fully split scalar CSR row 142664, above 670577. -/
theorem row_142664 : ordinaryPi (FullData.A.row (142664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 670577) := ⟨Elkies28.K28Z006.datum748.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142664 : Fin 149155) 670577
    Elkies28.K28Z006.datum748.translatedRoot Elkies28.K28Z006.datum749.translatedRoot Elkies28.K28Z006.datum750.translatedRoot
    Elkies28.K28Z006.datum748.exponent Elkies28.K28Z006.datum749.exponent Elkies28.K28Z006.datum750.exponent
    Elkies28.K28Z006.datum748.root Elkies28.K28Z006.datum749.root Elkies28.K28Z006.datum750.root
    54165 54166 54167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum748 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum748 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum748 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum749 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum749 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum749 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum750 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum750 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum750 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142664) =
      [(54165, 2), (54166, 2), (54167, 2)])

/-- Fully split scalar CSR row 142665, above 670711. -/
theorem row_142665 : ordinaryPi (FullData.A.row (142665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 670711) := ⟨Elkies28.K28Z006.datum757.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142665 : Fin 149155) 670711
    Elkies28.K28Z006.datum757.translatedRoot Elkies28.K28Z006.datum758.translatedRoot Elkies28.K28Z006.datum759.translatedRoot
    Elkies28.K28Z006.datum757.exponent Elkies28.K28Z006.datum758.exponent Elkies28.K28Z006.datum759.exponent
    Elkies28.K28Z006.datum757.root Elkies28.K28Z006.datum758.root Elkies28.K28Z006.datum759.root
    54174 54175 54176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum757 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum757 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum757 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum758 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum758 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum758 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum759 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum759 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum759 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142665) =
      [(54174, 2), (54175, 2), (54176, 2)])

/-- Fully split scalar CSR row 142666, above 670811. -/
theorem row_142666 : ordinaryPi (FullData.A.row (142666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 670811) := ⟨Elkies28.K28Z006.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142666 : Fin 149155) 670811
    Elkies28.K28Z006.datum761.translatedRoot Elkies28.K28Z006.datum762.translatedRoot Elkies28.K28Z006.datum763.translatedRoot
    Elkies28.K28Z006.datum761.exponent Elkies28.K28Z006.datum762.exponent Elkies28.K28Z006.datum763.exponent
    Elkies28.K28Z006.datum761.root Elkies28.K28Z006.datum762.root Elkies28.K28Z006.datum763.root
    54178 54179 54180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum761 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum761 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum761 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum762 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum762 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum762 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum763 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum763 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum763 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142666) =
      [(54178, 2), (54179, 2), (54180, 2)])

/-- Fully split scalar CSR row 142667, above 670931. -/
theorem row_142667 : ordinaryPi (FullData.A.row (142667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 670931) := ⟨Elkies28.K28Z006.datum769.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142667 : Fin 149155) 670931
    Elkies28.K28Z006.datum769.translatedRoot Elkies28.K28Z006.datum770.translatedRoot Elkies28.K28Z006.datum771.translatedRoot
    Elkies28.K28Z006.datum769.exponent Elkies28.K28Z006.datum770.exponent Elkies28.K28Z006.datum771.exponent
    Elkies28.K28Z006.datum769.root Elkies28.K28Z006.datum770.root Elkies28.K28Z006.datum771.root
    54186 54187 54188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum769 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum769 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum769 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum770 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum770 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum770 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum771 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum771 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum771 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142667) =
      [(54186, 2), (54187, 2), (54188, 2)])

/-- Fully split scalar CSR row 142668, above 670991. -/
theorem row_142668 : ordinaryPi (FullData.A.row (142668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 670991) := ⟨Elkies28.K28Z006.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142668 : Fin 149155) 670991
    Elkies28.K28Z006.datum773.translatedRoot Elkies28.K28Z006.datum774.translatedRoot Elkies28.K28Z006.datum775.translatedRoot
    Elkies28.K28Z006.datum773.exponent Elkies28.K28Z006.datum774.exponent Elkies28.K28Z006.datum775.exponent
    Elkies28.K28Z006.datum773.root Elkies28.K28Z006.datum774.root Elkies28.K28Z006.datum775.root
    54190 54191 54192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum773 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum773 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum773 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum774 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum774 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum774 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum775 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum775 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum775 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142668) =
      [(54190, 2), (54191, 2), (54192, 2)])

/-- Fully split scalar CSR row 142669, above 671219. -/
theorem row_142669 : ordinaryPi (FullData.A.row (142669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 671219) := ⟨Elkies28.K28Z006.datum782.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142669 : Fin 149155) 671219
    Elkies28.K28Z006.datum782.translatedRoot Elkies28.K28Z006.datum783.translatedRoot Elkies28.K28Z006.datum784.translatedRoot
    Elkies28.K28Z006.datum782.exponent Elkies28.K28Z006.datum783.exponent Elkies28.K28Z006.datum784.exponent
    Elkies28.K28Z006.datum782.root Elkies28.K28Z006.datum783.root Elkies28.K28Z006.datum784.root
    54199 54200 54201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum782 ∈ Elkies28.K28C270.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum782 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum782 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum783 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum783 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum783 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum784 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum784 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum784 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142669) =
      [(54199, 2), (54200, 2), (54201, 2)])

/-- Fully split scalar CSR row 142670, above 671233. -/
theorem row_142670 : ordinaryPi (FullData.A.row (142670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 671233) := ⟨Elkies28.K28Z006.datum785.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142670 : Fin 149155) 671233
    Elkies28.K28Z006.datum785.translatedRoot Elkies28.K28Z006.datum786.translatedRoot Elkies28.K28Z006.datum787.translatedRoot
    Elkies28.K28Z006.datum785.exponent Elkies28.K28Z006.datum786.exponent Elkies28.K28Z006.datum787.exponent
    Elkies28.K28Z006.datum785.root Elkies28.K28Z006.datum786.root Elkies28.K28Z006.datum787.root
    54202 54203 54204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum785 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum785 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum785 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum786 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum786 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum786 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum787 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum787 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum787 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142670) =
      [(54202, 2), (54203, 2), (54204, 2)])

/-- Fully split scalar CSR row 142671, above 671303. -/
theorem row_142671 : ordinaryPi (FullData.A.row (142671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 671303) := ⟨Elkies28.K28Z006.datum791.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142671 : Fin 149155) 671303
    Elkies28.K28Z006.datum791.translatedRoot Elkies28.K28Z006.datum792.translatedRoot Elkies28.K28Z006.datum793.translatedRoot
    Elkies28.K28Z006.datum791.exponent Elkies28.K28Z006.datum792.exponent Elkies28.K28Z006.datum793.exponent
    Elkies28.K28Z006.datum791.root Elkies28.K28Z006.datum792.root Elkies28.K28Z006.datum793.root
    54208 54209 54210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum791 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum791 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum791 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum792 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum792 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum792 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum793 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum793 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum793 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142671) =
      [(54208, 2), (54209, 2), (54210, 2)])

/-- Fully split scalar CSR row 142672, above 671417. -/
theorem row_142672 : ordinaryPi (FullData.A.row (142672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 671417) := ⟨Elkies28.K28Z006.datum801.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142672 : Fin 149155) 671417
    Elkies28.K28Z006.datum801.translatedRoot Elkies28.K28Z006.datum802.translatedRoot Elkies28.K28Z006.datum803.translatedRoot
    Elkies28.K28Z006.datum801.exponent Elkies28.K28Z006.datum802.exponent Elkies28.K28Z006.datum803.exponent
    Elkies28.K28Z006.datum801.root Elkies28.K28Z006.datum802.root Elkies28.K28Z006.datum803.root
    54218 54219 54220
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum801 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum801 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum801 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum802 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum802 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum802 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum803 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum803 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum803 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54220, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142672) =
      [(54218, 2), (54219, 2), (54220, 2)])

/-- Fully split scalar CSR row 142673, above 671519. -/
theorem row_142673 : ordinaryPi (FullData.A.row (142673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 671519) := ⟨Elkies28.K28Z006.datum807.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142673 : Fin 149155) 671519
    Elkies28.K28Z006.datum807.translatedRoot Elkies28.K28Z006.datum808.translatedRoot Elkies28.K28Z006.datum809.translatedRoot
    Elkies28.K28Z006.datum807.exponent Elkies28.K28Z006.datum808.exponent Elkies28.K28Z006.datum809.exponent
    Elkies28.K28Z006.datum807.root Elkies28.K28Z006.datum808.root Elkies28.K28Z006.datum809.root
    54224 54225 54226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum807 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum807 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum807 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum808 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum808 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum808 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum809 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum809 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum809 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142673) =
      [(54224, 2), (54225, 2), (54226, 2)])

/-- Fully split scalar CSR row 142674, above 671701. -/
theorem row_142674 : ordinaryPi (FullData.A.row (142674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 671701) := ⟨Elkies28.K28Z006.datum818.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142674 : Fin 149155) 671701
    Elkies28.K28Z006.datum818.translatedRoot Elkies28.K28Z006.datum819.translatedRoot Elkies28.K28Z006.datum820.translatedRoot
    Elkies28.K28Z006.datum818.exponent Elkies28.K28Z006.datum819.exponent Elkies28.K28Z006.datum820.exponent
    Elkies28.K28Z006.datum818.root Elkies28.K28Z006.datum819.root Elkies28.K28Z006.datum820.root
    54235 54236 54237
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum818 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum818 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum818 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum819 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum819 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum819 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum820 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum820 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum820 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54237, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142674) =
      [(54235, 2), (54236, 2), (54237, 2)])

/-- Fully split scalar CSR row 142675, above 671917. -/
theorem row_142675 : ordinaryPi (FullData.A.row (142675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 671917) := ⟨Elkies28.K28Z006.datum830.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142675 : Fin 149155) 671917
    Elkies28.K28Z006.datum830.translatedRoot Elkies28.K28Z006.datum831.translatedRoot Elkies28.K28Z006.datum832.translatedRoot
    Elkies28.K28Z006.datum830.exponent Elkies28.K28Z006.datum831.exponent Elkies28.K28Z006.datum832.exponent
    Elkies28.K28Z006.datum830.root Elkies28.K28Z006.datum831.root Elkies28.K28Z006.datum832.root
    54247 54248 54249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum830 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum830 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum830 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum831 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum831 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum831 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum832 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum832 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum832 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142675) =
      [(54247, 2), (54248, 2), (54249, 2)])

/-- Fully split scalar CSR row 142676, above 671939. -/
theorem row_142676 : ordinaryPi (FullData.A.row (142676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 671939) := ⟨Elkies28.K28Z006.datum835.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142676 : Fin 149155) 671939
    Elkies28.K28Z006.datum835.translatedRoot Elkies28.K28Z006.datum836.translatedRoot Elkies28.K28Z006.datum837.translatedRoot
    Elkies28.K28Z006.datum835.exponent Elkies28.K28Z006.datum836.exponent Elkies28.K28Z006.datum837.exponent
    Elkies28.K28Z006.datum835.root Elkies28.K28Z006.datum836.root Elkies28.K28Z006.datum837.root
    54252 54253 54254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum835 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum835 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum835 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum836 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum836 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum836 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum837 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum837 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum837 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142676) =
      [(54252, 2), (54253, 2), (54254, 2)])

/-- Fully split scalar CSR row 142677, above 671941. -/
theorem row_142677 : ordinaryPi (FullData.A.row (142677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 671941) := ⟨Elkies28.K28Z006.datum838.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142677 : Fin 149155) 671941
    Elkies28.K28Z006.datum838.translatedRoot Elkies28.K28Z006.datum839.translatedRoot Elkies28.K28Z006.datum840.translatedRoot
    Elkies28.K28Z006.datum838.exponent Elkies28.K28Z006.datum839.exponent Elkies28.K28Z006.datum840.exponent
    Elkies28.K28Z006.datum838.root Elkies28.K28Z006.datum839.root Elkies28.K28Z006.datum840.root
    54255 54256 54257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum838 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum838 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum838 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum839 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum839 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum839 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum840 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum840 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum840 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142677) =
      [(54255, 2), (54256, 2), (54257, 2)])

/-- Fully split scalar CSR row 142678, above 672107. -/
theorem row_142678 : ordinaryPi (FullData.A.row (142678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672107) := ⟨Elkies28.K28Z006.datum851.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142678 : Fin 149155) 672107
    Elkies28.K28Z006.datum851.translatedRoot Elkies28.K28Z006.datum852.translatedRoot Elkies28.K28Z006.datum853.translatedRoot
    Elkies28.K28Z006.datum851.exponent Elkies28.K28Z006.datum852.exponent Elkies28.K28Z006.datum853.exponent
    Elkies28.K28Z006.datum851.root Elkies28.K28Z006.datum852.root Elkies28.K28Z006.datum853.root
    54268 54269 54270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum851 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum851 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum851 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum852 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum852 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum852 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum853 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum853 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum853 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142678) =
      [(54268, 2), (54269, 2), (54270, 2)])

/-- Fully split scalar CSR row 142679, above 672127. -/
theorem row_142679 : ordinaryPi (FullData.A.row (142679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672127) := ⟨Elkies28.K28Z006.datum854.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142679 : Fin 149155) 672127
    Elkies28.K28Z006.datum854.translatedRoot Elkies28.K28Z006.datum855.translatedRoot Elkies28.K28Z006.datum856.translatedRoot
    Elkies28.K28Z006.datum854.exponent Elkies28.K28Z006.datum855.exponent Elkies28.K28Z006.datum856.exponent
    Elkies28.K28Z006.datum854.root Elkies28.K28Z006.datum855.root Elkies28.K28Z006.datum856.root
    54271 54272 54273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum854 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum854 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum854 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum855 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum855 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum855 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum856 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum856 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum856 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142679) =
      [(54271, 2), (54272, 2), (54273, 2)])

/-- Fully split scalar CSR row 142680, above 672167. -/
theorem row_142680 : ordinaryPi (FullData.A.row (142680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672167) := ⟨Elkies28.K28Z006.datum859.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142680 : Fin 149155) 672167
    Elkies28.K28Z006.datum859.translatedRoot Elkies28.K28Z006.datum860.translatedRoot Elkies28.K28Z006.datum861.translatedRoot
    Elkies28.K28Z006.datum859.exponent Elkies28.K28Z006.datum860.exponent Elkies28.K28Z006.datum861.exponent
    Elkies28.K28Z006.datum859.root Elkies28.K28Z006.datum860.root Elkies28.K28Z006.datum861.root
    54276 54277 54278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum859 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum859 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum859 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum860 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum860 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum860 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum861 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum861 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum861 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142680) =
      [(54276, 2), (54277, 2), (54278, 2)])

/-- Fully split scalar CSR row 142681, above 672169. -/
theorem row_142681 : ordinaryPi (FullData.A.row (142681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672169) := ⟨Elkies28.K28Z006.datum862.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142681 : Fin 149155) 672169
    Elkies28.K28Z006.datum862.translatedRoot Elkies28.K28Z006.datum863.translatedRoot Elkies28.K28Z006.datum864.translatedRoot
    Elkies28.K28Z006.datum862.exponent Elkies28.K28Z006.datum863.exponent Elkies28.K28Z006.datum864.exponent
    Elkies28.K28Z006.datum862.root Elkies28.K28Z006.datum863.root Elkies28.K28Z006.datum864.root
    54279 54280 54281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum862 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum862 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum862 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum863 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum863 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum863 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum864 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum864 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum864 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142681) =
      [(54279, 2), (54280, 2), (54281, 2)])

/-- Fully split scalar CSR row 142682, above 672223. -/
theorem row_142682 : ordinaryPi (FullData.A.row (142682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672223) := ⟨Elkies28.K28Z006.datum867.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142682 : Fin 149155) 672223
    Elkies28.K28Z006.datum867.translatedRoot Elkies28.K28Z006.datum868.translatedRoot Elkies28.K28Z006.datum869.translatedRoot
    Elkies28.K28Z006.datum867.exponent Elkies28.K28Z006.datum868.exponent Elkies28.K28Z006.datum869.exponent
    Elkies28.K28Z006.datum867.root Elkies28.K28Z006.datum868.root Elkies28.K28Z006.datum869.root
    54284 54285 54286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum867 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum867 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum867 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum868 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum868 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum868 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum869 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum869 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum869 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142682) =
      [(54284, 2), (54285, 2), (54286, 2)])

/-- Fully split scalar CSR row 142683, above 672293. -/
theorem row_142683 : ordinaryPi (FullData.A.row (142683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672293) := ⟨Elkies28.K28Z006.datum873.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142683 : Fin 149155) 672293
    Elkies28.K28Z006.datum873.translatedRoot Elkies28.K28Z006.datum874.translatedRoot Elkies28.K28Z006.datum875.translatedRoot
    Elkies28.K28Z006.datum873.exponent Elkies28.K28Z006.datum874.exponent Elkies28.K28Z006.datum875.exponent
    Elkies28.K28Z006.datum873.root Elkies28.K28Z006.datum874.root Elkies28.K28Z006.datum875.root
    54290 54291 54292
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum873 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum873 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum873 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum874 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum874 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum874 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum875 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum875 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum875 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54292, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142683) =
      [(54290, 2), (54291, 2), (54292, 2)])

/-- Fully split scalar CSR row 142684, above 672493. -/
theorem row_142684 : ordinaryPi (FullData.A.row (142684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672493) := ⟨Elkies28.K28Z006.datum884.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142684 : Fin 149155) 672493
    Elkies28.K28Z006.datum884.translatedRoot Elkies28.K28Z006.datum885.translatedRoot Elkies28.K28Z006.datum886.translatedRoot
    Elkies28.K28Z006.datum884.exponent Elkies28.K28Z006.datum885.exponent Elkies28.K28Z006.datum886.exponent
    Elkies28.K28Z006.datum884.root Elkies28.K28Z006.datum885.root Elkies28.K28Z006.datum886.root
    54301 54302 54303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum884 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum884 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum884 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum885 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum885 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum885 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum886 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum886 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum886 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142684) =
      [(54301, 2), (54302, 2), (54303, 2)])

/-- Fully split scalar CSR row 142685, above 672521. -/
theorem row_142685 : ordinaryPi (FullData.A.row (142685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672521) := ⟨Elkies28.K28Z006.datum888.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142685 : Fin 149155) 672521
    Elkies28.K28Z006.datum888.translatedRoot Elkies28.K28Z006.datum889.translatedRoot Elkies28.K28Z006.datum890.translatedRoot
    Elkies28.K28Z006.datum888.exponent Elkies28.K28Z006.datum889.exponent Elkies28.K28Z006.datum890.exponent
    Elkies28.K28Z006.datum888.root Elkies28.K28Z006.datum889.root Elkies28.K28Z006.datum890.root
    54305 54306 54307
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum888 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum888 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum888 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum889 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum889 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum889 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum890 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum890 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum890 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54307, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142685) =
      [(54305, 2), (54306, 2), (54307, 2)])

/-- Fully split scalar CSR row 142686, above 672557. -/
theorem row_142686 : ordinaryPi (FullData.A.row (142686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672557) := ⟨Elkies28.K28Z006.datum891.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142686 : Fin 149155) 672557
    Elkies28.K28Z006.datum891.translatedRoot Elkies28.K28Z006.datum892.translatedRoot Elkies28.K28Z006.datum893.translatedRoot
    Elkies28.K28Z006.datum891.exponent Elkies28.K28Z006.datum892.exponent Elkies28.K28Z006.datum893.exponent
    Elkies28.K28Z006.datum891.root Elkies28.K28Z006.datum892.root Elkies28.K28Z006.datum893.root
    54308 54309 54310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum891 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum891 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum891 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum892 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum892 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum892 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum893 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum893 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum893 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142686) =
      [(54308, 2), (54309, 2), (54310, 2)])

/-- Fully split scalar CSR row 142687, above 672757. -/
theorem row_142687 : ordinaryPi (FullData.A.row (142687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672757) := ⟨Elkies28.K28Z006.datum899.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142687 : Fin 149155) 672757
    Elkies28.K28Z006.datum899.translatedRoot Elkies28.K28Z006.datum900.translatedRoot Elkies28.K28Z006.datum901.translatedRoot
    Elkies28.K28Z006.datum899.exponent Elkies28.K28Z006.datum900.exponent Elkies28.K28Z006.datum901.exponent
    Elkies28.K28Z006.datum899.root Elkies28.K28Z006.datum900.root Elkies28.K28Z006.datum901.root
    54316 54317 54318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum899 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum899 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum899 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum900 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum900 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum900 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum901 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum901 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum901 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142687) =
      [(54316, 2), (54317, 2), (54318, 2)])

/-- Fully split scalar CSR row 142688, above 672803. -/
theorem row_142688 : ordinaryPi (FullData.A.row (142688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672803) := ⟨Elkies28.K28Z006.datum905.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142688 : Fin 149155) 672803
    Elkies28.K28Z006.datum905.translatedRoot Elkies28.K28Z006.datum906.translatedRoot Elkies28.K28Z006.datum907.translatedRoot
    Elkies28.K28Z006.datum905.exponent Elkies28.K28Z006.datum906.exponent Elkies28.K28Z006.datum907.exponent
    Elkies28.K28Z006.datum905.root Elkies28.K28Z006.datum906.root Elkies28.K28Z006.datum907.root
    54322 54323 54324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum905 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum905 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum905 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum906 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum906 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum906 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum907 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum907 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum907 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142688) =
      [(54322, 2), (54323, 2), (54324, 2)])

/-- Fully split scalar CSR row 142689, above 672863. -/
theorem row_142689 : ordinaryPi (FullData.A.row (142689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672863) := ⟨Elkies28.K28Z006.datum909.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142689 : Fin 149155) 672863
    Elkies28.K28Z006.datum909.translatedRoot Elkies28.K28Z006.datum910.translatedRoot Elkies28.K28Z006.datum911.translatedRoot
    Elkies28.K28Z006.datum909.exponent Elkies28.K28Z006.datum910.exponent Elkies28.K28Z006.datum911.exponent
    Elkies28.K28Z006.datum909.root Elkies28.K28Z006.datum910.root Elkies28.K28Z006.datum911.root
    54326 54327 54328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum909 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum909 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum909 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum910 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum910 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum910 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum911 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum911 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum911 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142689) =
      [(54326, 2), (54327, 2), (54328, 2)])

/-- Fully split scalar CSR row 142690, above 672977. -/
theorem row_142690 : ordinaryPi (FullData.A.row (142690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672977) := ⟨Elkies28.K28Z006.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142690 : Fin 149155) 672977
    Elkies28.K28Z006.datum918.translatedRoot Elkies28.K28Z006.datum919.translatedRoot Elkies28.K28Z006.datum920.translatedRoot
    Elkies28.K28Z006.datum918.exponent Elkies28.K28Z006.datum919.exponent Elkies28.K28Z006.datum920.exponent
    Elkies28.K28Z006.datum918.root Elkies28.K28Z006.datum919.root Elkies28.K28Z006.datum920.root
    54335 54336 54337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum918 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum918 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum918 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum919 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum919 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum919 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum920 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum920 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum920 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142690) =
      [(54335, 2), (54336, 2), (54337, 2)])

/-- Fully split scalar CSR row 142691, above 672983. -/
theorem row_142691 : ordinaryPi (FullData.A.row (142691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 672983) := ⟨Elkies28.K28Z006.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142691 : Fin 149155) 672983
    Elkies28.K28Z006.datum921.translatedRoot Elkies28.K28Z006.datum922.translatedRoot Elkies28.K28Z006.datum923.translatedRoot
    Elkies28.K28Z006.datum921.exponent Elkies28.K28Z006.datum922.exponent Elkies28.K28Z006.datum923.exponent
    Elkies28.K28Z006.datum921.root Elkies28.K28Z006.datum922.root Elkies28.K28Z006.datum923.root
    54338 54339 54340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum921 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum921 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum921 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum922 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum922 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum922 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum923 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum923 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum923 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142691) =
      [(54338, 2), (54339, 2), (54340, 2)])

/-- Fully split scalar CSR row 142692, above 673117. -/
theorem row_142692 : ordinaryPi (FullData.A.row (142692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673117) := ⟨Elkies28.K28Z006.datum929.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142692 : Fin 149155) 673117
    Elkies28.K28Z006.datum929.translatedRoot Elkies28.K28Z006.datum930.translatedRoot Elkies28.K28Z006.datum931.translatedRoot
    Elkies28.K28Z006.datum929.exponent Elkies28.K28Z006.datum930.exponent Elkies28.K28Z006.datum931.exponent
    Elkies28.K28Z006.datum929.root Elkies28.K28Z006.datum930.root Elkies28.K28Z006.datum931.root
    54346 54347 54348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum929 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum929 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum929 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum930 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum930 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum930 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum931 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum931 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum931 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142692) =
      [(54346, 2), (54347, 2), (54348, 2)])

/-- Fully split scalar CSR row 142693, above 673201. -/
theorem row_142693 : ordinaryPi (FullData.A.row (142693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673201) := ⟨Elkies28.K28Z006.datum935.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142693 : Fin 149155) 673201
    Elkies28.K28Z006.datum935.translatedRoot Elkies28.K28Z006.datum936.translatedRoot Elkies28.K28Z006.datum937.translatedRoot
    Elkies28.K28Z006.datum935.exponent Elkies28.K28Z006.datum936.exponent Elkies28.K28Z006.datum937.exponent
    Elkies28.K28Z006.datum935.root Elkies28.K28Z006.datum936.root Elkies28.K28Z006.datum937.root
    54352 54353 54354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum935 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum935 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum935 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum936 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum936 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum936 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum937 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum937 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum937 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142693) =
      [(54352, 2), (54353, 2), (54354, 2)])

/-- Fully split scalar CSR row 142694, above 673241. -/
theorem row_142694 : ordinaryPi (FullData.A.row (142694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673241) := ⟨Elkies28.K28Z006.datum940.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142694 : Fin 149155) 673241
    Elkies28.K28Z006.datum940.translatedRoot Elkies28.K28Z006.datum941.translatedRoot Elkies28.K28Z006.datum942.translatedRoot
    Elkies28.K28Z006.datum940.exponent Elkies28.K28Z006.datum941.exponent Elkies28.K28Z006.datum942.exponent
    Elkies28.K28Z006.datum940.root Elkies28.K28Z006.datum941.root Elkies28.K28Z006.datum942.root
    54357 54358 54359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum940 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum940 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum940 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum941 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum941 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum941 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum942 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum942 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum942 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142694) =
      [(54357, 2), (54358, 2), (54359, 2)])

/-- Fully split scalar CSR row 142695, above 673247. -/
theorem row_142695 : ordinaryPi (FullData.A.row (142695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673247) := ⟨Elkies28.K28Z006.datum943.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142695 : Fin 149155) 673247
    Elkies28.K28Z006.datum943.translatedRoot Elkies28.K28Z006.datum944.translatedRoot Elkies28.K28Z006.datum945.translatedRoot
    Elkies28.K28Z006.datum943.exponent Elkies28.K28Z006.datum944.exponent Elkies28.K28Z006.datum945.exponent
    Elkies28.K28Z006.datum943.root Elkies28.K28Z006.datum944.root Elkies28.K28Z006.datum945.root
    54360 54361 54362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum943 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum943 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum943 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum944 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum944 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum944 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum945 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum945 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum945 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142695) =
      [(54360, 2), (54361, 2), (54362, 2)])

/-- Fully split scalar CSR row 142696, above 673313. -/
theorem row_142696 : ordinaryPi (FullData.A.row (142696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673313) := ⟨Elkies28.K28Z006.datum949.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142696 : Fin 149155) 673313
    Elkies28.K28Z006.datum949.translatedRoot Elkies28.K28Z006.datum950.translatedRoot Elkies28.K28Z006.datum951.translatedRoot
    Elkies28.K28Z006.datum949.exponent Elkies28.K28Z006.datum950.exponent Elkies28.K28Z006.datum951.exponent
    Elkies28.K28Z006.datum949.root Elkies28.K28Z006.datum950.root Elkies28.K28Z006.datum951.root
    54366 54367 54368
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum949 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum949 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum949 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum950 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum950 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum950 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum951 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum951 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum951 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54368, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142696) =
      [(54366, 2), (54367, 2), (54368, 2)])

/-- Fully split scalar CSR row 142697, above 673327. -/
theorem row_142697 : ordinaryPi (FullData.A.row (142697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673327) := ⟨Elkies28.K28Z006.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142697 : Fin 149155) 673327
    Elkies28.K28Z006.datum952.translatedRoot Elkies28.K28Z006.datum953.translatedRoot Elkies28.K28Z006.datum954.translatedRoot
    Elkies28.K28Z006.datum952.exponent Elkies28.K28Z006.datum953.exponent Elkies28.K28Z006.datum954.exponent
    Elkies28.K28Z006.datum952.root Elkies28.K28Z006.datum953.root Elkies28.K28Z006.datum954.root
    54369 54370 54371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum952 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum952 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum952 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum953 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum953 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum953 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum954 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum954 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum954 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142697) =
      [(54369, 2), (54370, 2), (54371, 2)])

/-- Fully split scalar CSR row 142698, above 673403. -/
theorem row_142698 : ordinaryPi (FullData.A.row (142698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673403) := ⟨Elkies28.K28Z006.datum959.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142698 : Fin 149155) 673403
    Elkies28.K28Z006.datum959.translatedRoot Elkies28.K28Z006.datum960.translatedRoot Elkies28.K28Z006.datum961.translatedRoot
    Elkies28.K28Z006.datum959.exponent Elkies28.K28Z006.datum960.exponent Elkies28.K28Z006.datum961.exponent
    Elkies28.K28Z006.datum959.root Elkies28.K28Z006.datum960.root Elkies28.K28Z006.datum961.root
    54376 54377 54378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum959 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum959 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum959 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum960 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum960 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum960 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum961 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum961 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum961 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142698) =
      [(54376, 2), (54377, 2), (54378, 2)])

/-- Fully split scalar CSR row 142699, above 673499. -/
theorem row_142699 : ordinaryPi (FullData.A.row (142699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673499) := ⟨Elkies28.K28Z006.datum968.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142699 : Fin 149155) 673499
    Elkies28.K28Z006.datum968.translatedRoot Elkies28.K28Z006.datum969.translatedRoot Elkies28.K28Z006.datum970.translatedRoot
    Elkies28.K28Z006.datum968.exponent Elkies28.K28Z006.datum969.exponent Elkies28.K28Z006.datum970.exponent
    Elkies28.K28Z006.datum968.root Elkies28.K28Z006.datum969.root Elkies28.K28Z006.datum970.root
    54385 54386 54387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum968 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum968 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum968 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum969 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum969 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum969 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum970 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum970 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum970 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142699) =
      [(54385, 2), (54386, 2), (54387, 2)])

/-- Fully split scalar CSR row 142700, above 673613. -/
theorem row_142700 : ordinaryPi (FullData.A.row (142700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673613) := ⟨Elkies28.K28Z006.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142700 : Fin 149155) 673613
    Elkies28.K28Z006.datum977.translatedRoot Elkies28.K28Z006.datum978.translatedRoot Elkies28.K28Z006.datum979.translatedRoot
    Elkies28.K28Z006.datum977.exponent Elkies28.K28Z006.datum978.exponent Elkies28.K28Z006.datum979.exponent
    Elkies28.K28Z006.datum977.root Elkies28.K28Z006.datum978.root Elkies28.K28Z006.datum979.root
    54394 54395 54396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum977 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum977 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum977 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum978 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum978 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum978 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum979 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum979 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum979 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142700) =
      [(54394, 2), (54395, 2), (54396, 2)])

/-- Fully split scalar CSR row 142701, above 673619. -/
theorem row_142701 : ordinaryPi (FullData.A.row (142701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673619) := ⟨Elkies28.K28Z006.datum980.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142701 : Fin 149155) 673619
    Elkies28.K28Z006.datum980.translatedRoot Elkies28.K28Z006.datum981.translatedRoot Elkies28.K28Z006.datum982.translatedRoot
    Elkies28.K28Z006.datum980.exponent Elkies28.K28Z006.datum981.exponent Elkies28.K28Z006.datum982.exponent
    Elkies28.K28Z006.datum980.root Elkies28.K28Z006.datum981.root Elkies28.K28Z006.datum982.root
    54397 54398 54399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum980 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum980 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum980 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum981 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum981 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum981 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum982 ∈ Elkies28.K28C271.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum982 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum982 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142701) =
      [(54397, 2), (54398, 2), (54399, 2)])

/-- Fully split scalar CSR row 142702, above 673637. -/
theorem row_142702 : ordinaryPi (FullData.A.row (142702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673637) := ⟨Elkies28.K28Z006.datum983.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142702 : Fin 149155) 673637
    Elkies28.K28Z006.datum983.translatedRoot Elkies28.K28Z006.datum984.translatedRoot Elkies28.K28Z006.datum985.translatedRoot
    Elkies28.K28Z006.datum983.exponent Elkies28.K28Z006.datum984.exponent Elkies28.K28Z006.datum985.exponent
    Elkies28.K28Z006.datum983.root Elkies28.K28Z006.datum984.root Elkies28.K28Z006.datum985.root
    54400 54401 54402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum983 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum983 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum983 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum984 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum984 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum984 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum985 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum985 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum985 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142702) =
      [(54400, 2), (54401, 2), (54402, 2)])

/-- Fully split scalar CSR row 142703, above 673639. -/
theorem row_142703 : ordinaryPi (FullData.A.row (142703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673639) := ⟨Elkies28.K28Z006.datum986.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142703 : Fin 149155) 673639
    Elkies28.K28Z006.datum986.translatedRoot Elkies28.K28Z006.datum987.translatedRoot Elkies28.K28Z006.datum988.translatedRoot
    Elkies28.K28Z006.datum986.exponent Elkies28.K28Z006.datum987.exponent Elkies28.K28Z006.datum988.exponent
    Elkies28.K28Z006.datum986.root Elkies28.K28Z006.datum987.root Elkies28.K28Z006.datum988.root
    54403 54404 54405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum986 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum986 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum986 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum987 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum987 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum987 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum988 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum988 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum988 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142703) =
      [(54403, 2), (54404, 2), (54405, 2)])

/-- Fully split scalar CSR row 142704, above 673787. -/
theorem row_142704 : ordinaryPi (FullData.A.row (142704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673787) := ⟨Elkies28.K28Z006.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142704 : Fin 149155) 673787
    Elkies28.K28Z006.datum993.translatedRoot Elkies28.K28Z006.datum994.translatedRoot Elkies28.K28Z006.datum995.translatedRoot
    Elkies28.K28Z006.datum993.exponent Elkies28.K28Z006.datum994.exponent Elkies28.K28Z006.datum995.exponent
    Elkies28.K28Z006.datum993.root Elkies28.K28Z006.datum994.root Elkies28.K28Z006.datum995.root
    54410 54411 54412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum993 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum993 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum993 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum994 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum994 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum994 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum995 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum995 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum995 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142704) =
      [(54410, 2), (54411, 2), (54412, 2)])

/-- Fully split scalar CSR row 142705, above 673811. -/
theorem row_142705 : ordinaryPi (FullData.A.row (142705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 673811) := ⟨Elkies28.K28Z006.datum997.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142705 : Fin 149155) 673811
    Elkies28.K28Z006.datum997.translatedRoot Elkies28.K28Z006.datum998.translatedRoot Elkies28.K28Z006.datum999.translatedRoot
    Elkies28.K28Z006.datum997.exponent Elkies28.K28Z006.datum998.exponent Elkies28.K28Z006.datum999.exponent
    Elkies28.K28Z006.datum997.root Elkies28.K28Z006.datum998.root Elkies28.K28Z006.datum999.root
    54414 54415 54416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum997 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum997 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum997 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum998 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum998 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum998 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum999 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum999 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum999 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142705) =
      [(54414, 2), (54415, 2), (54416, 2)])

/-- Fully split scalar CSR row 142706, above 674269. -/
theorem row_142706 : ordinaryPi (FullData.A.row (142706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674269) := ⟨Elkies28.K28Z007.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142706 : Fin 149155) 674269
    Elkies28.K28Z007.datum020.translatedRoot Elkies28.K28Z007.datum021.translatedRoot Elkies28.K28Z007.datum022.translatedRoot
    Elkies28.K28Z007.datum020.exponent Elkies28.K28Z007.datum021.exponent Elkies28.K28Z007.datum022.exponent
    Elkies28.K28Z007.datum020.root Elkies28.K28Z007.datum021.root Elkies28.K28Z007.datum022.root
    54437 54438 54439
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum020 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum020 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum020 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum021 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum021 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum021 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum022 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum022 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum022 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54439, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142706) =
      [(54437, 2), (54438, 2), (54439, 2)])

/-- Fully split scalar CSR row 142707, above 674321. -/
theorem row_142707 : ordinaryPi (FullData.A.row (142707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674321) := ⟨Elkies28.K28Z007.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142707 : Fin 149155) 674321
    Elkies28.K28Z007.datum023.translatedRoot Elkies28.K28Z007.datum024.translatedRoot Elkies28.K28Z007.datum025.translatedRoot
    Elkies28.K28Z007.datum023.exponent Elkies28.K28Z007.datum024.exponent Elkies28.K28Z007.datum025.exponent
    Elkies28.K28Z007.datum023.root Elkies28.K28Z007.datum024.root Elkies28.K28Z007.datum025.root
    54440 54441 54442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum023 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum023 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum023 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum024 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum024 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum024 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum025 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum025 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum025 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142707) =
      [(54440, 2), (54441, 2), (54442, 2)])

/-- Fully split scalar CSR row 142708, above 674371. -/
theorem row_142708 : ordinaryPi (FullData.A.row (142708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674371) := ⟨Elkies28.K28Z007.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142708 : Fin 149155) 674371
    Elkies28.K28Z007.datum028.translatedRoot Elkies28.K28Z007.datum029.translatedRoot Elkies28.K28Z007.datum030.translatedRoot
    Elkies28.K28Z007.datum028.exponent Elkies28.K28Z007.datum029.exponent Elkies28.K28Z007.datum030.exponent
    Elkies28.K28Z007.datum028.root Elkies28.K28Z007.datum029.root Elkies28.K28Z007.datum030.root
    54445 54446 54447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum028 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum028 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum028 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum029 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum029 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum029 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum030 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum030 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum030 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142708) =
      [(54445, 2), (54446, 2), (54447, 2)])

/-- Fully split scalar CSR row 142709, above 674483. -/
theorem row_142709 : ordinaryPi (FullData.A.row (142709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674483) := ⟨Elkies28.K28Z007.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142709 : Fin 149155) 674483
    Elkies28.K28Z007.datum033.translatedRoot Elkies28.K28Z007.datum034.translatedRoot Elkies28.K28Z007.datum035.translatedRoot
    Elkies28.K28Z007.datum033.exponent Elkies28.K28Z007.datum034.exponent Elkies28.K28Z007.datum035.exponent
    Elkies28.K28Z007.datum033.root Elkies28.K28Z007.datum034.root Elkies28.K28Z007.datum035.root
    54450 54451 54452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum033 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum033 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum033 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum034 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum034 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum034 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum035 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum035 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum035 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142709) =
      [(54450, 2), (54451, 2), (54452, 2)])

/-- Fully split scalar CSR row 142710, above 674533. -/
theorem row_142710 : ordinaryPi (FullData.A.row (142710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674533) := ⟨Elkies28.K28Z007.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142710 : Fin 149155) 674533
    Elkies28.K28Z007.datum036.translatedRoot Elkies28.K28Z007.datum037.translatedRoot Elkies28.K28Z007.datum038.translatedRoot
    Elkies28.K28Z007.datum036.exponent Elkies28.K28Z007.datum037.exponent Elkies28.K28Z007.datum038.exponent
    Elkies28.K28Z007.datum036.root Elkies28.K28Z007.datum037.root Elkies28.K28Z007.datum038.root
    54453 54454 54455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum036 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum036 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum036 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum037 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum037 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum037 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum038 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum038 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum038 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142710) =
      [(54453, 2), (54454, 2), (54455, 2)])

/-- Fully split scalar CSR row 142711, above 674537. -/
theorem row_142711 : ordinaryPi (FullData.A.row (142711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674537) := ⟨Elkies28.K28Z007.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142711 : Fin 149155) 674537
    Elkies28.K28Z007.datum039.translatedRoot Elkies28.K28Z007.datum040.translatedRoot Elkies28.K28Z007.datum041.translatedRoot
    Elkies28.K28Z007.datum039.exponent Elkies28.K28Z007.datum040.exponent Elkies28.K28Z007.datum041.exponent
    Elkies28.K28Z007.datum039.root Elkies28.K28Z007.datum040.root Elkies28.K28Z007.datum041.root
    54456 54457 54458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum039 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum039 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum039 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum040 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum040 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum040 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum041 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum041 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum041 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142711) =
      [(54456, 2), (54457, 2), (54458, 2)])

/-- Fully split scalar CSR row 142712, above 674647. -/
theorem row_142712 : ordinaryPi (FullData.A.row (142712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674647) := ⟨Elkies28.K28Z007.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142712 : Fin 149155) 674647
    Elkies28.K28Z007.datum043.translatedRoot Elkies28.K28Z007.datum044.translatedRoot Elkies28.K28Z007.datum045.translatedRoot
    Elkies28.K28Z007.datum043.exponent Elkies28.K28Z007.datum044.exponent Elkies28.K28Z007.datum045.exponent
    Elkies28.K28Z007.datum043.root Elkies28.K28Z007.datum044.root Elkies28.K28Z007.datum045.root
    54460 54461 54462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum043 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum043 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum043 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum044 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum044 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum044 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum045 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum045 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum045 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142712) =
      [(54460, 2), (54461, 2), (54462, 2)])

/-- Fully split scalar CSR row 142713, above 674717. -/
theorem row_142713 : ordinaryPi (FullData.A.row (142713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674717) := ⟨Elkies28.K28Z007.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142713 : Fin 149155) 674717
    Elkies28.K28Z007.datum051.translatedRoot Elkies28.K28Z007.datum052.translatedRoot Elkies28.K28Z007.datum053.translatedRoot
    Elkies28.K28Z007.datum051.exponent Elkies28.K28Z007.datum052.exponent Elkies28.K28Z007.datum053.exponent
    Elkies28.K28Z007.datum051.root Elkies28.K28Z007.datum052.root Elkies28.K28Z007.datum053.root
    54468 54469 54470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum051 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum051 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum051 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum052 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum052 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum052 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum053 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum053 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum053 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142713) =
      [(54468, 2), (54469, 2), (54470, 2)])

/-- Fully split scalar CSR row 142714, above 674731. -/
theorem row_142714 : ordinaryPi (FullData.A.row (142714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674731) := ⟨Elkies28.K28Z007.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142714 : Fin 149155) 674731
    Elkies28.K28Z007.datum054.translatedRoot Elkies28.K28Z007.datum055.translatedRoot Elkies28.K28Z007.datum056.translatedRoot
    Elkies28.K28Z007.datum054.exponent Elkies28.K28Z007.datum055.exponent Elkies28.K28Z007.datum056.exponent
    Elkies28.K28Z007.datum054.root Elkies28.K28Z007.datum055.root Elkies28.K28Z007.datum056.root
    54471 54472 54473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum054 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum054 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum054 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum055 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum055 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum055 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum056 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum056 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum056 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142714) =
      [(54471, 2), (54472, 2), (54473, 2)])

/-- Fully split scalar CSR row 142715, above 674759. -/
theorem row_142715 : ordinaryPi (FullData.A.row (142715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674759) := ⟨Elkies28.K28Z007.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142715 : Fin 149155) 674759
    Elkies28.K28Z007.datum058.translatedRoot Elkies28.K28Z007.datum059.translatedRoot Elkies28.K28Z007.datum060.translatedRoot
    Elkies28.K28Z007.datum058.exponent Elkies28.K28Z007.datum059.exponent Elkies28.K28Z007.datum060.exponent
    Elkies28.K28Z007.datum058.root Elkies28.K28Z007.datum059.root Elkies28.K28Z007.datum060.root
    54475 54476 54477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum058 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum058 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum058 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum059 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum059 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum059 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum060 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum060 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum060 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142715) =
      [(54475, 2), (54476, 2), (54477, 2)])

/-- Fully split scalar CSR row 142716, above 674833. -/
theorem row_142716 : ordinaryPi (FullData.A.row (142716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674833) := ⟨Elkies28.K28Z007.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142716 : Fin 149155) 674833
    Elkies28.K28Z007.datum065.translatedRoot Elkies28.K28Z007.datum066.translatedRoot Elkies28.K28Z007.datum067.translatedRoot
    Elkies28.K28Z007.datum065.exponent Elkies28.K28Z007.datum066.exponent Elkies28.K28Z007.datum067.exponent
    Elkies28.K28Z007.datum065.root Elkies28.K28Z007.datum066.root Elkies28.K28Z007.datum067.root
    54482 54483 54484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum065 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum065 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum065 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum066 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum066 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum066 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum067 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum067 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum067 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142716) =
      [(54482, 2), (54483, 2), (54484, 2)])

/-- Fully split scalar CSR row 142717, above 674837. -/
theorem row_142717 : ordinaryPi (FullData.A.row (142717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674837) := ⟨Elkies28.K28Z007.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142717 : Fin 149155) 674837
    Elkies28.K28Z007.datum068.translatedRoot Elkies28.K28Z007.datum069.translatedRoot Elkies28.K28Z007.datum070.translatedRoot
    Elkies28.K28Z007.datum068.exponent Elkies28.K28Z007.datum069.exponent Elkies28.K28Z007.datum070.exponent
    Elkies28.K28Z007.datum068.root Elkies28.K28Z007.datum069.root Elkies28.K28Z007.datum070.root
    54485 54486 54487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum068 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum068 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum068 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum069 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum069 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum069 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum070 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum070 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum070 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142717) =
      [(54485, 2), (54486, 2), (54487, 2)])

/-- Fully split scalar CSR row 142718, above 674987. -/
theorem row_142718 : ordinaryPi (FullData.A.row (142718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 674987) := ⟨Elkies28.K28Z007.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142718 : Fin 149155) 674987
    Elkies28.K28Z007.datum077.translatedRoot Elkies28.K28Z007.datum078.translatedRoot Elkies28.K28Z007.datum079.translatedRoot
    Elkies28.K28Z007.datum077.exponent Elkies28.K28Z007.datum078.exponent Elkies28.K28Z007.datum079.exponent
    Elkies28.K28Z007.datum077.root Elkies28.K28Z007.datum078.root Elkies28.K28Z007.datum079.root
    54494 54495 54496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum077 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum077 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum077 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum078 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum078 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum078 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum079 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum079 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum079 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142718) =
      [(54494, 2), (54495, 2), (54496, 2)])

/-- Fully split scalar CSR row 142719, above 675313. -/
theorem row_142719 : ordinaryPi (FullData.A.row (142719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 675313) := ⟨Elkies28.K28Z007.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142719 : Fin 149155) 675313
    Elkies28.K28Z007.datum091.translatedRoot Elkies28.K28Z007.datum092.translatedRoot Elkies28.K28Z007.datum093.translatedRoot
    Elkies28.K28Z007.datum091.exponent Elkies28.K28Z007.datum092.exponent Elkies28.K28Z007.datum093.exponent
    Elkies28.K28Z007.datum091.root Elkies28.K28Z007.datum092.root Elkies28.K28Z007.datum093.root
    54508 54509 54510
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum091 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum091 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum091 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum092 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum092 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum092 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum093 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum093 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum093 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54510, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142719) =
      [(54508, 2), (54509, 2), (54510, 2)])

/-- Fully split scalar CSR row 142720, above 675413. -/
theorem row_142720 : ordinaryPi (FullData.A.row (142720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 675413) := ⟨Elkies28.K28Z007.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142720 : Fin 149155) 675413
    Elkies28.K28Z007.datum098.translatedRoot Elkies28.K28Z007.datum099.translatedRoot Elkies28.K28Z007.datum100.translatedRoot
    Elkies28.K28Z007.datum098.exponent Elkies28.K28Z007.datum099.exponent Elkies28.K28Z007.datum100.exponent
    Elkies28.K28Z007.datum098.root Elkies28.K28Z007.datum099.root Elkies28.K28Z007.datum100.root
    54515 54516 54517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum098 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum098 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum098 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum099 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum099 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum099 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum100 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum100 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum100 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142720) =
      [(54515, 2), (54516, 2), (54517, 2)])

/-- Fully split scalar CSR row 142721, above 675511. -/
theorem row_142721 : ordinaryPi (FullData.A.row (142721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 675511) := ⟨Elkies28.K28Z007.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142721 : Fin 149155) 675511
    Elkies28.K28Z007.datum105.translatedRoot Elkies28.K28Z007.datum106.translatedRoot Elkies28.K28Z007.datum107.translatedRoot
    Elkies28.K28Z007.datum105.exponent Elkies28.K28Z007.datum106.exponent Elkies28.K28Z007.datum107.exponent
    Elkies28.K28Z007.datum105.root Elkies28.K28Z007.datum106.root Elkies28.K28Z007.datum107.root
    54522 54523 54524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum105 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum105 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum105 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum106 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum106 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum106 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum107 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum107 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum107 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142721) =
      [(54522, 2), (54523, 2), (54524, 2)])

/-- Fully split scalar CSR row 142722, above 675551. -/
theorem row_142722 : ordinaryPi (FullData.A.row (142722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 675551) := ⟨Elkies28.K28Z007.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142722 : Fin 149155) 675551
    Elkies28.K28Z007.datum109.translatedRoot Elkies28.K28Z007.datum110.translatedRoot Elkies28.K28Z007.datum111.translatedRoot
    Elkies28.K28Z007.datum109.exponent Elkies28.K28Z007.datum110.exponent Elkies28.K28Z007.datum111.exponent
    Elkies28.K28Z007.datum109.root Elkies28.K28Z007.datum110.root Elkies28.K28Z007.datum111.root
    54526 54527 54528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum109 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum109 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum109 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum110 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum110 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum110 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum111 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum111 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum111 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142722) =
      [(54526, 2), (54527, 2), (54528, 2)])

/-- Fully split scalar CSR row 142723, above 675607. -/
theorem row_142723 : ordinaryPi (FullData.A.row (142723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 675607) := ⟨Elkies28.K28Z007.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142723 : Fin 149155) 675607
    Elkies28.K28Z007.datum116.translatedRoot Elkies28.K28Z007.datum117.translatedRoot Elkies28.K28Z007.datum118.translatedRoot
    Elkies28.K28Z007.datum116.exponent Elkies28.K28Z007.datum117.exponent Elkies28.K28Z007.datum118.exponent
    Elkies28.K28Z007.datum116.root Elkies28.K28Z007.datum117.root Elkies28.K28Z007.datum118.root
    54533 54534 54535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum116 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum116 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum116 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum117 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum117 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum117 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum118 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum118 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum118 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142723) =
      [(54533, 2), (54534, 2), (54535, 2)])

/-- Fully split scalar CSR row 142724, above 675823. -/
theorem row_142724 : ordinaryPi (FullData.A.row (142724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 675823) := ⟨Elkies28.K28Z007.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142724 : Fin 149155) 675823
    Elkies28.K28Z007.datum126.translatedRoot Elkies28.K28Z007.datum127.translatedRoot Elkies28.K28Z007.datum128.translatedRoot
    Elkies28.K28Z007.datum126.exponent Elkies28.K28Z007.datum127.exponent Elkies28.K28Z007.datum128.exponent
    Elkies28.K28Z007.datum126.root Elkies28.K28Z007.datum127.root Elkies28.K28Z007.datum128.root
    54543 54544 54545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum126 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum126 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum126 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum127 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum127 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum127 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum128 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum128 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum128 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142724) =
      [(54543, 2), (54544, 2), (54545, 2)])

/-- Fully split scalar CSR row 142725, above 675839. -/
theorem row_142725 : ordinaryPi (FullData.A.row (142725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 675839) := ⟨Elkies28.K28Z007.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142725 : Fin 149155) 675839
    Elkies28.K28Z007.datum130.translatedRoot Elkies28.K28Z007.datum131.translatedRoot Elkies28.K28Z007.datum132.translatedRoot
    Elkies28.K28Z007.datum130.exponent Elkies28.K28Z007.datum131.exponent Elkies28.K28Z007.datum132.exponent
    Elkies28.K28Z007.datum130.root Elkies28.K28Z007.datum131.root Elkies28.K28Z007.datum132.root
    54547 54548 54549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum130 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum130 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum130 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum131 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum131 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum131 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum132 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum132 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum132 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142725) =
      [(54547, 2), (54548, 2), (54549, 2)])

/-- Fully split scalar CSR row 142726, above 675841. -/
theorem row_142726 : ordinaryPi (FullData.A.row (142726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 675841) := ⟨Elkies28.K28Z007.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142726 : Fin 149155) 675841
    Elkies28.K28Z007.datum133.translatedRoot Elkies28.K28Z007.datum134.translatedRoot Elkies28.K28Z007.datum135.translatedRoot
    Elkies28.K28Z007.datum133.exponent Elkies28.K28Z007.datum134.exponent Elkies28.K28Z007.datum135.exponent
    Elkies28.K28Z007.datum133.root Elkies28.K28Z007.datum134.root Elkies28.K28Z007.datum135.root
    54550 54551 54552
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum133 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum133 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum133 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum134 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum134 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum134 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum135 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum135 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum135 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54552, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142726) =
      [(54550, 2), (54551, 2), (54552, 2)])

/-- Fully split scalar CSR row 142727, above 675889. -/
theorem row_142727 : ordinaryPi (FullData.A.row (142727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 675889) := ⟨Elkies28.K28Z007.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142727 : Fin 149155) 675889
    Elkies28.K28Z007.datum138.translatedRoot Elkies28.K28Z007.datum139.translatedRoot Elkies28.K28Z007.datum140.translatedRoot
    Elkies28.K28Z007.datum138.exponent Elkies28.K28Z007.datum139.exponent Elkies28.K28Z007.datum140.exponent
    Elkies28.K28Z007.datum138.root Elkies28.K28Z007.datum139.root Elkies28.K28Z007.datum140.root
    54555 54556 54557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum138 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum138 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum138 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum139 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum139 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum139 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum140 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum140 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum140 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142727) =
      [(54555, 2), (54556, 2), (54557, 2)])

/-- Fully split scalar CSR row 142728, above 675929. -/
theorem row_142728 : ordinaryPi (FullData.A.row (142728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 675929) := ⟨Elkies28.K28Z007.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142728 : Fin 149155) 675929
    Elkies28.K28Z007.datum141.translatedRoot Elkies28.K28Z007.datum142.translatedRoot Elkies28.K28Z007.datum143.translatedRoot
    Elkies28.K28Z007.datum141.exponent Elkies28.K28Z007.datum142.exponent Elkies28.K28Z007.datum143.exponent
    Elkies28.K28Z007.datum141.root Elkies28.K28Z007.datum142.root Elkies28.K28Z007.datum143.root
    54558 54559 54560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum141 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum141 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum141 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum142 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum142 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum142 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum143 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum143 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum143 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142728) =
      [(54558, 2), (54559, 2), (54560, 2)])

/-- Fully split scalar CSR row 142729, above 675979. -/
theorem row_142729 : ordinaryPi (FullData.A.row (142729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 675979) := ⟨Elkies28.K28Z007.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142729 : Fin 149155) 675979
    Elkies28.K28Z007.datum146.translatedRoot Elkies28.K28Z007.datum147.translatedRoot Elkies28.K28Z007.datum148.translatedRoot
    Elkies28.K28Z007.datum146.exponent Elkies28.K28Z007.datum147.exponent Elkies28.K28Z007.datum148.exponent
    Elkies28.K28Z007.datum146.root Elkies28.K28Z007.datum147.root Elkies28.K28Z007.datum148.root
    54563 54564 54565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum146 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum146 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum146 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum147 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum147 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum147 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum148 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum148 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum148 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142729) =
      [(54563, 2), (54564, 2), (54565, 2)])

/-- Fully split scalar CSR row 142730, above 676007. -/
theorem row_142730 : ordinaryPi (FullData.A.row (142730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676007) := ⟨Elkies28.K28Z007.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142730 : Fin 149155) 676007
    Elkies28.K28Z007.datum149.translatedRoot Elkies28.K28Z007.datum150.translatedRoot Elkies28.K28Z007.datum151.translatedRoot
    Elkies28.K28Z007.datum149.exponent Elkies28.K28Z007.datum150.exponent Elkies28.K28Z007.datum151.exponent
    Elkies28.K28Z007.datum149.root Elkies28.K28Z007.datum150.root Elkies28.K28Z007.datum151.root
    54566 54567 54568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum149 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum149 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum149 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum150 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum150 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum150 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum151 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum151 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum151 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142730) =
      [(54566, 2), (54567, 2), (54568, 2)])

/-- Fully split scalar CSR row 142731, above 676037. -/
theorem row_142731 : ordinaryPi (FullData.A.row (142731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676037) := ⟨Elkies28.K28Z007.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142731 : Fin 149155) 676037
    Elkies28.K28Z007.datum153.translatedRoot Elkies28.K28Z007.datum154.translatedRoot Elkies28.K28Z007.datum155.translatedRoot
    Elkies28.K28Z007.datum153.exponent Elkies28.K28Z007.datum154.exponent Elkies28.K28Z007.datum155.exponent
    Elkies28.K28Z007.datum153.root Elkies28.K28Z007.datum154.root Elkies28.K28Z007.datum155.root
    54570 54571 54572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum153 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum153 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum153 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum154 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum154 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum154 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum155 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum155 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum155 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142731) =
      [(54570, 2), (54571, 2), (54572, 2)])

/-- Fully split scalar CSR row 142732, above 676111. -/
theorem row_142732 : ordinaryPi (FullData.A.row (142732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676111) := ⟨Elkies28.K28Z007.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142732 : Fin 149155) 676111
    Elkies28.K28Z007.datum161.translatedRoot Elkies28.K28Z007.datum162.translatedRoot Elkies28.K28Z007.datum163.translatedRoot
    Elkies28.K28Z007.datum161.exponent Elkies28.K28Z007.datum162.exponent Elkies28.K28Z007.datum163.exponent
    Elkies28.K28Z007.datum161.root Elkies28.K28Z007.datum162.root Elkies28.K28Z007.datum163.root
    54578 54579 54580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum161 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum161 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum161 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum162 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum162 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum162 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum163 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum163 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum163 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142732) =
      [(54578, 2), (54579, 2), (54580, 2)])

/-- Fully split scalar CSR row 142733, above 676171. -/
theorem row_142733 : ordinaryPi (FullData.A.row (142733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676171) := ⟨Elkies28.K28Z007.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142733 : Fin 149155) 676171
    Elkies28.K28Z007.datum164.translatedRoot Elkies28.K28Z007.datum165.translatedRoot Elkies28.K28Z007.datum166.translatedRoot
    Elkies28.K28Z007.datum164.exponent Elkies28.K28Z007.datum165.exponent Elkies28.K28Z007.datum166.exponent
    Elkies28.K28Z007.datum164.root Elkies28.K28Z007.datum165.root Elkies28.K28Z007.datum166.root
    54581 54582 54583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum164 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum164 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum164 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum165 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum165 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum165 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum166 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum166 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum166 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142733) =
      [(54581, 2), (54582, 2), (54583, 2)])

/-- Fully split scalar CSR row 142734, above 676217. -/
theorem row_142734 : ordinaryPi (FullData.A.row (142734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676217) := ⟨Elkies28.K28Z007.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142734 : Fin 149155) 676217
    Elkies28.K28Z007.datum168.translatedRoot Elkies28.K28Z007.datum169.translatedRoot Elkies28.K28Z007.datum170.translatedRoot
    Elkies28.K28Z007.datum168.exponent Elkies28.K28Z007.datum169.exponent Elkies28.K28Z007.datum170.exponent
    Elkies28.K28Z007.datum168.root Elkies28.K28Z007.datum169.root Elkies28.K28Z007.datum170.root
    54585 54586 54587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum168 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum168 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum168 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum169 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum169 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum169 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum170 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum170 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum170 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142734) =
      [(54585, 2), (54586, 2), (54587, 2)])

/-- Fully split scalar CSR row 142735, above 676241. -/
theorem row_142735 : ordinaryPi (FullData.A.row (142735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676241) := ⟨Elkies28.K28Z007.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142735 : Fin 149155) 676241
    Elkies28.K28Z007.datum172.translatedRoot Elkies28.K28Z007.datum173.translatedRoot Elkies28.K28Z007.datum174.translatedRoot
    Elkies28.K28Z007.datum172.exponent Elkies28.K28Z007.datum173.exponent Elkies28.K28Z007.datum174.exponent
    Elkies28.K28Z007.datum172.root Elkies28.K28Z007.datum173.root Elkies28.K28Z007.datum174.root
    54589 54590 54591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum172 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum172 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum172 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum173 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum173 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum173 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum174 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum174 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum174 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142735) =
      [(54589, 2), (54590, 2), (54591, 2)])

/-- Fully split scalar CSR row 142736, above 676259. -/
theorem row_142736 : ordinaryPi (FullData.A.row (142736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676259) := ⟨Elkies28.K28Z007.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142736 : Fin 149155) 676259
    Elkies28.K28Z007.datum175.translatedRoot Elkies28.K28Z007.datum176.translatedRoot Elkies28.K28Z007.datum177.translatedRoot
    Elkies28.K28Z007.datum175.exponent Elkies28.K28Z007.datum176.exponent Elkies28.K28Z007.datum177.exponent
    Elkies28.K28Z007.datum175.root Elkies28.K28Z007.datum176.root Elkies28.K28Z007.datum177.root
    54592 54593 54594
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum175 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum175 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum175 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum176 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum176 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum176 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum177 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum177 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum177 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54594, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142736) =
      [(54592, 2), (54593, 2), (54594, 2)])

/-- Fully split scalar CSR row 142737, above 676289. -/
theorem row_142737 : ordinaryPi (FullData.A.row (142737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676289) := ⟨Elkies28.K28Z007.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142737 : Fin 149155) 676289
    Elkies28.K28Z007.datum179.translatedRoot Elkies28.K28Z007.datum180.translatedRoot Elkies28.K28Z007.datum181.translatedRoot
    Elkies28.K28Z007.datum179.exponent Elkies28.K28Z007.datum180.exponent Elkies28.K28Z007.datum181.exponent
    Elkies28.K28Z007.datum179.root Elkies28.K28Z007.datum180.root Elkies28.K28Z007.datum181.root
    54596 54597 54598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum179 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum179 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum179 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum180 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum180 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum180 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum181 ∈ Elkies28.K28C272.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum181 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum181 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142737) =
      [(54596, 2), (54597, 2), (54598, 2)])

/-- Fully split scalar CSR row 142738, above 676339. -/
theorem row_142738 : ordinaryPi (FullData.A.row (142738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676339) := ⟨Elkies28.K28Z007.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142738 : Fin 149155) 676339
    Elkies28.K28Z007.datum184.translatedRoot Elkies28.K28Z007.datum185.translatedRoot Elkies28.K28Z007.datum186.translatedRoot
    Elkies28.K28Z007.datum184.exponent Elkies28.K28Z007.datum185.exponent Elkies28.K28Z007.datum186.exponent
    Elkies28.K28Z007.datum184.root Elkies28.K28Z007.datum185.root Elkies28.K28Z007.datum186.root
    54601 54602 54603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum184 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum184 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum184 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum185 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum185 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum185 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum186 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum186 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum186 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142738) =
      [(54601, 2), (54602, 2), (54603, 2)])

/-- Fully split scalar CSR row 142739, above 676363. -/
theorem row_142739 : ordinaryPi (FullData.A.row (142739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676363) := ⟨Elkies28.K28Z007.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142739 : Fin 149155) 676363
    Elkies28.K28Z007.datum187.translatedRoot Elkies28.K28Z007.datum188.translatedRoot Elkies28.K28Z007.datum189.translatedRoot
    Elkies28.K28Z007.datum187.exponent Elkies28.K28Z007.datum188.exponent Elkies28.K28Z007.datum189.exponent
    Elkies28.K28Z007.datum187.root Elkies28.K28Z007.datum188.root Elkies28.K28Z007.datum189.root
    54604 54605 54606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum187 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum187 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum187 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum188 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum188 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum188 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum189 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum189 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum189 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142739) =
      [(54604, 2), (54605, 2), (54606, 2)])

/-- Fully split scalar CSR row 142740, above 676409. -/
theorem row_142740 : ordinaryPi (FullData.A.row (142740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676409) := ⟨Elkies28.K28Z007.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142740 : Fin 149155) 676409
    Elkies28.K28Z007.datum191.translatedRoot Elkies28.K28Z007.datum192.translatedRoot Elkies28.K28Z007.datum193.translatedRoot
    Elkies28.K28Z007.datum191.exponent Elkies28.K28Z007.datum192.exponent Elkies28.K28Z007.datum193.exponent
    Elkies28.K28Z007.datum191.root Elkies28.K28Z007.datum192.root Elkies28.K28Z007.datum193.root
    54608 54609 54610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum191 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum191 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum191 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum192 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum192 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum192 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum193 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum193 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum193 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142740) =
      [(54608, 2), (54609, 2), (54610, 2)])

/-- Fully split scalar CSR row 142741, above 676703. -/
theorem row_142741 : ordinaryPi (FullData.A.row (142741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676703) := ⟨Elkies28.K28Z007.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142741 : Fin 149155) 676703
    Elkies28.K28Z007.datum201.translatedRoot Elkies28.K28Z007.datum202.translatedRoot Elkies28.K28Z007.datum203.translatedRoot
    Elkies28.K28Z007.datum201.exponent Elkies28.K28Z007.datum202.exponent Elkies28.K28Z007.datum203.exponent
    Elkies28.K28Z007.datum201.root Elkies28.K28Z007.datum202.root Elkies28.K28Z007.datum203.root
    54618 54619 54620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum201 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum201 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum201 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum202 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum202 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum202 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum203 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum203 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum203 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142741) =
      [(54618, 2), (54619, 2), (54620, 2)])

/-- Fully split scalar CSR row 142742, above 676751. -/
theorem row_142742 : ordinaryPi (FullData.A.row (142742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676751) := ⟨Elkies28.K28Z007.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142742 : Fin 149155) 676751
    Elkies28.K28Z007.datum207.translatedRoot Elkies28.K28Z007.datum208.translatedRoot Elkies28.K28Z007.datum209.translatedRoot
    Elkies28.K28Z007.datum207.exponent Elkies28.K28Z007.datum208.exponent Elkies28.K28Z007.datum209.exponent
    Elkies28.K28Z007.datum207.root Elkies28.K28Z007.datum208.root Elkies28.K28Z007.datum209.root
    54624 54625 54626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum207 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum207 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum207 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum208 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum208 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum208 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum209 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum209 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum209 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142742) =
      [(54624, 2), (54625, 2), (54626, 2)])

/-- Fully split scalar CSR row 142743, above 676763. -/
theorem row_142743 : ordinaryPi (FullData.A.row (142743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676763) := ⟨Elkies28.K28Z007.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142743 : Fin 149155) 676763
    Elkies28.K28Z007.datum210.translatedRoot Elkies28.K28Z007.datum211.translatedRoot Elkies28.K28Z007.datum212.translatedRoot
    Elkies28.K28Z007.datum210.exponent Elkies28.K28Z007.datum211.exponent Elkies28.K28Z007.datum212.exponent
    Elkies28.K28Z007.datum210.root Elkies28.K28Z007.datum211.root Elkies28.K28Z007.datum212.root
    54627 54628 54629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum210 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum210 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum210 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum211 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum211 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum211 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum212 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum212 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum212 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142743) =
      [(54627, 2), (54628, 2), (54629, 2)])

/-- Fully split scalar CSR row 142744, above 676771. -/
theorem row_142744 : ordinaryPi (FullData.A.row (142744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676771) := ⟨Elkies28.K28Z007.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142744 : Fin 149155) 676771
    Elkies28.K28Z007.datum213.translatedRoot Elkies28.K28Z007.datum214.translatedRoot Elkies28.K28Z007.datum215.translatedRoot
    Elkies28.K28Z007.datum213.exponent Elkies28.K28Z007.datum214.exponent Elkies28.K28Z007.datum215.exponent
    Elkies28.K28Z007.datum213.root Elkies28.K28Z007.datum214.root Elkies28.K28Z007.datum215.root
    54630 54631 54632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum213 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum213 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum213 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum214 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum214 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum214 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum215 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum215 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum215 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142744) =
      [(54630, 2), (54631, 2), (54632, 2)])

/-- Fully split scalar CSR row 142745, above 676903. -/
theorem row_142745 : ordinaryPi (FullData.A.row (142745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676903) := ⟨Elkies28.K28Z007.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142745 : Fin 149155) 676903
    Elkies28.K28Z007.datum219.translatedRoot Elkies28.K28Z007.datum220.translatedRoot Elkies28.K28Z007.datum221.translatedRoot
    Elkies28.K28Z007.datum219.exponent Elkies28.K28Z007.datum220.exponent Elkies28.K28Z007.datum221.exponent
    Elkies28.K28Z007.datum219.root Elkies28.K28Z007.datum220.root Elkies28.K28Z007.datum221.root
    54636 54637 54638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum219 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum219 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum219 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum220 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum220 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum220 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum221 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum221 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum221 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142745) =
      [(54636, 2), (54637, 2), (54638, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
