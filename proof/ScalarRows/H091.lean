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
/-- Fully split scalar CSR row 142746, above 676909. -/
theorem row_142746 : ordinaryPi (FullData.A.row (142746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676909) := ⟨Elkies28.K28Z007.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142746 : Fin 149155) 676909
    Elkies28.K28Z007.datum222.translatedRoot Elkies28.K28Z007.datum223.translatedRoot Elkies28.K28Z007.datum224.translatedRoot
    Elkies28.K28Z007.datum222.exponent Elkies28.K28Z007.datum223.exponent Elkies28.K28Z007.datum224.exponent
    Elkies28.K28Z007.datum222.root Elkies28.K28Z007.datum223.root Elkies28.K28Z007.datum224.root
    54639 54640 54641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum222 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum222 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum222 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum223 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum223 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum223 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum224 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum224 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum224 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142746) =
      [(54639, 2), (54640, 2), (54641, 2)])

/-- Fully split scalar CSR row 142747, above 676943. -/
theorem row_142747 : ordinaryPi (FullData.A.row (142747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676943) := ⟨Elkies28.K28Z007.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142747 : Fin 149155) 676943
    Elkies28.K28Z007.datum227.translatedRoot Elkies28.K28Z007.datum228.translatedRoot Elkies28.K28Z007.datum229.translatedRoot
    Elkies28.K28Z007.datum227.exponent Elkies28.K28Z007.datum228.exponent Elkies28.K28Z007.datum229.exponent
    Elkies28.K28Z007.datum227.root Elkies28.K28Z007.datum228.root Elkies28.K28Z007.datum229.root
    54644 54645 54646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum227 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum227 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum227 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum228 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum228 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum228 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum229 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum229 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum229 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142747) =
      [(54644, 2), (54645, 2), (54646, 2)])

/-- Fully split scalar CSR row 142748, above 676981. -/
theorem row_142748 : ordinaryPi (FullData.A.row (142748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 676981) := ⟨Elkies28.K28Z007.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142748 : Fin 149155) 676981
    Elkies28.K28Z007.datum233.translatedRoot Elkies28.K28Z007.datum234.translatedRoot Elkies28.K28Z007.datum235.translatedRoot
    Elkies28.K28Z007.datum233.exponent Elkies28.K28Z007.datum234.exponent Elkies28.K28Z007.datum235.exponent
    Elkies28.K28Z007.datum233.root Elkies28.K28Z007.datum234.root Elkies28.K28Z007.datum235.root
    54650 54651 54652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum233 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum233 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum233 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum234 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum234 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum234 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum235 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum235 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum235 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142748) =
      [(54650, 2), (54651, 2), (54652, 2)])

/-- Fully split scalar CSR row 142749, above 677011. -/
theorem row_142749 : ordinaryPi (FullData.A.row (142749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 677011) := ⟨Elkies28.K28Z007.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142749 : Fin 149155) 677011
    Elkies28.K28Z007.datum237.translatedRoot Elkies28.K28Z007.datum238.translatedRoot Elkies28.K28Z007.datum239.translatedRoot
    Elkies28.K28Z007.datum237.exponent Elkies28.K28Z007.datum238.exponent Elkies28.K28Z007.datum239.exponent
    Elkies28.K28Z007.datum237.root Elkies28.K28Z007.datum238.root Elkies28.K28Z007.datum239.root
    54654 54655 54656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum237 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum237 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum237 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum238 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum238 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum238 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum239 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum239 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum239 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142749) =
      [(54654, 2), (54655, 2), (54656, 2)])

/-- Fully split scalar CSR row 142750, above 677041. -/
theorem row_142750 : ordinaryPi (FullData.A.row (142750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 677041) := ⟨Elkies28.K28Z007.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142750 : Fin 149155) 677041
    Elkies28.K28Z007.datum241.translatedRoot Elkies28.K28Z007.datum242.translatedRoot Elkies28.K28Z007.datum243.translatedRoot
    Elkies28.K28Z007.datum241.exponent Elkies28.K28Z007.datum242.exponent Elkies28.K28Z007.datum243.exponent
    Elkies28.K28Z007.datum241.root Elkies28.K28Z007.datum242.root Elkies28.K28Z007.datum243.root
    54658 54659 54660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum241 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum241 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum241 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum242 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum242 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum242 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum243 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum243 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum243 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142750) =
      [(54658, 2), (54659, 2), (54660, 2)])

/-- Fully split scalar CSR row 142751, above 677077. -/
theorem row_142751 : ordinaryPi (FullData.A.row (142751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 677077) := ⟨Elkies28.K28Z007.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142751 : Fin 149155) 677077
    Elkies28.K28Z007.datum244.translatedRoot Elkies28.K28Z007.datum245.translatedRoot Elkies28.K28Z007.datum246.translatedRoot
    Elkies28.K28Z007.datum244.exponent Elkies28.K28Z007.datum245.exponent Elkies28.K28Z007.datum246.exponent
    Elkies28.K28Z007.datum244.root Elkies28.K28Z007.datum245.root Elkies28.K28Z007.datum246.root
    54661 54662 54663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum244 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum244 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum244 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum245 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum245 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum245 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum246 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum246 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum246 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142751) =
      [(54661, 2), (54662, 2), (54663, 2)])

/-- Fully split scalar CSR row 142752, above 677081. -/
theorem row_142752 : ordinaryPi (FullData.A.row (142752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 677081) := ⟨Elkies28.K28Z007.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142752 : Fin 149155) 677081
    Elkies28.K28Z007.datum247.translatedRoot Elkies28.K28Z007.datum248.translatedRoot Elkies28.K28Z007.datum249.translatedRoot
    Elkies28.K28Z007.datum247.exponent Elkies28.K28Z007.datum248.exponent Elkies28.K28Z007.datum249.exponent
    Elkies28.K28Z007.datum247.root Elkies28.K28Z007.datum248.root Elkies28.K28Z007.datum249.root
    54664 54665 54666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum247 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum247 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum247 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum248 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum248 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum248 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum249 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum249 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum249 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142752) =
      [(54664, 2), (54665, 2), (54666, 2)])

/-- Fully split scalar CSR row 142753, above 677177. -/
theorem row_142753 : ordinaryPi (FullData.A.row (142753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 677177) := ⟨Elkies28.K28Z007.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142753 : Fin 149155) 677177
    Elkies28.K28Z007.datum256.translatedRoot Elkies28.K28Z007.datum257.translatedRoot Elkies28.K28Z007.datum258.translatedRoot
    Elkies28.K28Z007.datum256.exponent Elkies28.K28Z007.datum257.exponent Elkies28.K28Z007.datum258.exponent
    Elkies28.K28Z007.datum256.root Elkies28.K28Z007.datum257.root Elkies28.K28Z007.datum258.root
    54673 54674 54675
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum256 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum256 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum256 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum257 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum257 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum257 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum258 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum258 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum258 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54675, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142753) =
      [(54673, 2), (54674, 2), (54675, 2)])

/-- Fully split scalar CSR row 142754, above 677231. -/
theorem row_142754 : ordinaryPi (FullData.A.row (142754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 677231) := ⟨Elkies28.K28Z007.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142754 : Fin 149155) 677231
    Elkies28.K28Z007.datum261.translatedRoot Elkies28.K28Z007.datum262.translatedRoot Elkies28.K28Z007.datum263.translatedRoot
    Elkies28.K28Z007.datum261.exponent Elkies28.K28Z007.datum262.exponent Elkies28.K28Z007.datum263.exponent
    Elkies28.K28Z007.datum261.root Elkies28.K28Z007.datum262.root Elkies28.K28Z007.datum263.root
    54678 54679 54680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum261 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum261 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum261 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum262 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum262 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum262 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum263 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum263 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum263 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142754) =
      [(54678, 2), (54679, 2), (54680, 2)])

/-- Fully split scalar CSR row 142755, above 677531. -/
theorem row_142755 : ordinaryPi (FullData.A.row (142755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 677531) := ⟨Elkies28.K28Z007.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142755 : Fin 149155) 677531
    Elkies28.K28Z007.datum275.translatedRoot Elkies28.K28Z007.datum276.translatedRoot Elkies28.K28Z007.datum277.translatedRoot
    Elkies28.K28Z007.datum275.exponent Elkies28.K28Z007.datum276.exponent Elkies28.K28Z007.datum277.exponent
    Elkies28.K28Z007.datum275.root Elkies28.K28Z007.datum276.root Elkies28.K28Z007.datum277.root
    54692 54693 54694
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum275 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum275 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum275 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum276 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum276 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum276 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum277 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum277 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum277 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54694, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142755) =
      [(54692, 2), (54693, 2), (54694, 2)])

/-- Fully split scalar CSR row 142756, above 677791. -/
theorem row_142756 : ordinaryPi (FullData.A.row (142756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 677791) := ⟨Elkies28.K28Z007.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142756 : Fin 149155) 677791
    Elkies28.K28Z007.datum289.translatedRoot Elkies28.K28Z007.datum290.translatedRoot Elkies28.K28Z007.datum291.translatedRoot
    Elkies28.K28Z007.datum289.exponent Elkies28.K28Z007.datum290.exponent Elkies28.K28Z007.datum291.exponent
    Elkies28.K28Z007.datum289.root Elkies28.K28Z007.datum290.root Elkies28.K28Z007.datum291.root
    54706 54707 54708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum289 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum289 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum289 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum290 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum290 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum290 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum291 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum291 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum291 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142756) =
      [(54706, 2), (54707, 2), (54708, 2)])

/-- Fully split scalar CSR row 142757, above 677813. -/
theorem row_142757 : ordinaryPi (FullData.A.row (142757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 677813) := ⟨Elkies28.K28Z007.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142757 : Fin 149155) 677813
    Elkies28.K28Z007.datum292.translatedRoot Elkies28.K28Z007.datum293.translatedRoot Elkies28.K28Z007.datum294.translatedRoot
    Elkies28.K28Z007.datum292.exponent Elkies28.K28Z007.datum293.exponent Elkies28.K28Z007.datum294.exponent
    Elkies28.K28Z007.datum292.root Elkies28.K28Z007.datum293.root Elkies28.K28Z007.datum294.root
    54709 54710 54711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum292 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum292 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum292 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum293 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum293 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum293 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum294 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum294 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum294 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142757) =
      [(54709, 2), (54710, 2), (54711, 2)])

/-- Fully split scalar CSR row 142758, above 677953. -/
theorem row_142758 : ordinaryPi (FullData.A.row (142758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 677953) := ⟨Elkies28.K28Z007.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142758 : Fin 149155) 677953
    Elkies28.K28Z007.datum299.translatedRoot Elkies28.K28Z007.datum300.translatedRoot Elkies28.K28Z007.datum301.translatedRoot
    Elkies28.K28Z007.datum299.exponent Elkies28.K28Z007.datum300.exponent Elkies28.K28Z007.datum301.exponent
    Elkies28.K28Z007.datum299.root Elkies28.K28Z007.datum300.root Elkies28.K28Z007.datum301.root
    54716 54717 54718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum299 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum299 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum299 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum300 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum300 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum300 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum301 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum301 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum301 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142758) =
      [(54716, 2), (54717, 2), (54718, 2)])

/-- Fully split scalar CSR row 142759, above 678229. -/
theorem row_142759 : ordinaryPi (FullData.A.row (142759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678229) := ⟨Elkies28.K28Z007.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142759 : Fin 149155) 678229
    Elkies28.K28Z007.datum311.translatedRoot Elkies28.K28Z007.datum312.translatedRoot Elkies28.K28Z007.datum313.translatedRoot
    Elkies28.K28Z007.datum311.exponent Elkies28.K28Z007.datum312.exponent Elkies28.K28Z007.datum313.exponent
    Elkies28.K28Z007.datum311.root Elkies28.K28Z007.datum312.root Elkies28.K28Z007.datum313.root
    54728 54729 54730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum311 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum311 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum311 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum312 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum312 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum312 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum313 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum313 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum313 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142759) =
      [(54728, 2), (54729, 2), (54730, 2)])

/-- Fully split scalar CSR row 142760, above 678371. -/
theorem row_142760 : ordinaryPi (FullData.A.row (142760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678371) := ⟨Elkies28.K28Z007.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142760 : Fin 149155) 678371
    Elkies28.K28Z007.datum317.translatedRoot Elkies28.K28Z007.datum318.translatedRoot Elkies28.K28Z007.datum319.translatedRoot
    Elkies28.K28Z007.datum317.exponent Elkies28.K28Z007.datum318.exponent Elkies28.K28Z007.datum319.exponent
    Elkies28.K28Z007.datum317.root Elkies28.K28Z007.datum318.root Elkies28.K28Z007.datum319.root
    54734 54735 54736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum317 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum317 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum317 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum318 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum318 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum318 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum319 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum319 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum319 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142760) =
      [(54734, 2), (54735, 2), (54736, 2)])

/-- Fully split scalar CSR row 142761, above 678553. -/
theorem row_142761 : ordinaryPi (FullData.A.row (142761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678553) := ⟨Elkies28.K28Z007.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142761 : Fin 149155) 678553
    Elkies28.K28Z007.datum326.translatedRoot Elkies28.K28Z007.datum327.translatedRoot Elkies28.K28Z007.datum328.translatedRoot
    Elkies28.K28Z007.datum326.exponent Elkies28.K28Z007.datum327.exponent Elkies28.K28Z007.datum328.exponent
    Elkies28.K28Z007.datum326.root Elkies28.K28Z007.datum327.root Elkies28.K28Z007.datum328.root
    54743 54744 54745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum326 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum326 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum326 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum327 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum327 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum327 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum328 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum328 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum328 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142761) =
      [(54743, 2), (54744, 2), (54745, 2)])

/-- Fully split scalar CSR row 142762, above 678563. -/
theorem row_142762 : ordinaryPi (FullData.A.row (142762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678563) := ⟨Elkies28.K28Z007.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142762 : Fin 149155) 678563
    Elkies28.K28Z007.datum329.translatedRoot Elkies28.K28Z007.datum330.translatedRoot Elkies28.K28Z007.datum331.translatedRoot
    Elkies28.K28Z007.datum329.exponent Elkies28.K28Z007.datum330.exponent Elkies28.K28Z007.datum331.exponent
    Elkies28.K28Z007.datum329.root Elkies28.K28Z007.datum330.root Elkies28.K28Z007.datum331.root
    54746 54747 54748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum329 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum329 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum329 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum330 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum330 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum330 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum331 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum331 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum331 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142762) =
      [(54746, 2), (54747, 2), (54748, 2)])

/-- Fully split scalar CSR row 142763, above 678593. -/
theorem row_142763 : ordinaryPi (FullData.A.row (142763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678593) := ⟨Elkies28.K28Z007.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142763 : Fin 149155) 678593
    Elkies28.K28Z007.datum334.translatedRoot Elkies28.K28Z007.datum335.translatedRoot Elkies28.K28Z007.datum336.translatedRoot
    Elkies28.K28Z007.datum334.exponent Elkies28.K28Z007.datum335.exponent Elkies28.K28Z007.datum336.exponent
    Elkies28.K28Z007.datum334.root Elkies28.K28Z007.datum335.root Elkies28.K28Z007.datum336.root
    54751 54752 54753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum334 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum334 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum334 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum335 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum335 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum335 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum336 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum336 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum336 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142763) =
      [(54751, 2), (54752, 2), (54753, 2)])

/-- Fully split scalar CSR row 142764, above 678649. -/
theorem row_142764 : ordinaryPi (FullData.A.row (142764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678649) := ⟨Elkies28.K28Z007.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142764 : Fin 149155) 678649
    Elkies28.K28Z007.datum339.translatedRoot Elkies28.K28Z007.datum340.translatedRoot Elkies28.K28Z007.datum341.translatedRoot
    Elkies28.K28Z007.datum339.exponent Elkies28.K28Z007.datum340.exponent Elkies28.K28Z007.datum341.exponent
    Elkies28.K28Z007.datum339.root Elkies28.K28Z007.datum340.root Elkies28.K28Z007.datum341.root
    54756 54757 54758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum339 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum339 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum339 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum340 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum340 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum340 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum341 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum341 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum341 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142764) =
      [(54756, 2), (54757, 2), (54758, 2)])

/-- Fully split scalar CSR row 142765, above 678659. -/
theorem row_142765 : ordinaryPi (FullData.A.row (142765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678659) := ⟨Elkies28.K28Z007.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142765 : Fin 149155) 678659
    Elkies28.K28Z007.datum343.translatedRoot Elkies28.K28Z007.datum344.translatedRoot Elkies28.K28Z007.datum345.translatedRoot
    Elkies28.K28Z007.datum343.exponent Elkies28.K28Z007.datum344.exponent Elkies28.K28Z007.datum345.exponent
    Elkies28.K28Z007.datum343.root Elkies28.K28Z007.datum344.root Elkies28.K28Z007.datum345.root
    54760 54761 54762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum343 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum343 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum343 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum344 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum344 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum344 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum345 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum345 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum345 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142765) =
      [(54760, 2), (54761, 2), (54762, 2)])

/-- Fully split scalar CSR row 142766, above 678719. -/
theorem row_142766 : ordinaryPi (FullData.A.row (142766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678719) := ⟨Elkies28.K28Z007.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142766 : Fin 149155) 678719
    Elkies28.K28Z007.datum346.translatedRoot Elkies28.K28Z007.datum347.translatedRoot Elkies28.K28Z007.datum348.translatedRoot
    Elkies28.K28Z007.datum346.exponent Elkies28.K28Z007.datum347.exponent Elkies28.K28Z007.datum348.exponent
    Elkies28.K28Z007.datum346.root Elkies28.K28Z007.datum347.root Elkies28.K28Z007.datum348.root
    54763 54764 54765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum346 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum346 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum346 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum347 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum347 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum347 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum348 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum348 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum348 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142766) =
      [(54763, 2), (54764, 2), (54765, 2)])

/-- Fully split scalar CSR row 142767, above 678721. -/
theorem row_142767 : ordinaryPi (FullData.A.row (142767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678721) := ⟨Elkies28.K28Z007.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142767 : Fin 149155) 678721
    Elkies28.K28Z007.datum349.translatedRoot Elkies28.K28Z007.datum350.translatedRoot Elkies28.K28Z007.datum351.translatedRoot
    Elkies28.K28Z007.datum349.exponent Elkies28.K28Z007.datum350.exponent Elkies28.K28Z007.datum351.exponent
    Elkies28.K28Z007.datum349.root Elkies28.K28Z007.datum350.root Elkies28.K28Z007.datum351.root
    54766 54767 54768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum349 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum349 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum349 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum350 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum350 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum350 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum351 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum351 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum351 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142767) =
      [(54766, 2), (54767, 2), (54768, 2)])

/-- Fully split scalar CSR row 142768, above 678767. -/
theorem row_142768 : ordinaryPi (FullData.A.row (142768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678767) := ⟨Elkies28.K28Z007.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142768 : Fin 149155) 678767
    Elkies28.K28Z007.datum355.translatedRoot Elkies28.K28Z007.datum356.translatedRoot Elkies28.K28Z007.datum357.translatedRoot
    Elkies28.K28Z007.datum355.exponent Elkies28.K28Z007.datum356.exponent Elkies28.K28Z007.datum357.exponent
    Elkies28.K28Z007.datum355.root Elkies28.K28Z007.datum356.root Elkies28.K28Z007.datum357.root
    54772 54773 54774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum355 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum355 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum355 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum356 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum356 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum356 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum357 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum357 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum357 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142768) =
      [(54772, 2), (54773, 2), (54774, 2)])

/-- Fully split scalar CSR row 142769, above 678809. -/
theorem row_142769 : ordinaryPi (FullData.A.row (142769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678809) := ⟨Elkies28.K28Z007.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142769 : Fin 149155) 678809
    Elkies28.K28Z007.datum359.translatedRoot Elkies28.K28Z007.datum360.translatedRoot Elkies28.K28Z007.datum361.translatedRoot
    Elkies28.K28Z007.datum359.exponent Elkies28.K28Z007.datum360.exponent Elkies28.K28Z007.datum361.exponent
    Elkies28.K28Z007.datum359.root Elkies28.K28Z007.datum360.root Elkies28.K28Z007.datum361.root
    54776 54777 54778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum359 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum359 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum359 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum360 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum360 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum360 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum361 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum361 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum361 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142769) =
      [(54776, 2), (54777, 2), (54778, 2)])

/-- Fully split scalar CSR row 142770, above 678823. -/
theorem row_142770 : ordinaryPi (FullData.A.row (142770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678823) := ⟨Elkies28.K28Z007.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142770 : Fin 149155) 678823
    Elkies28.K28Z007.datum362.translatedRoot Elkies28.K28Z007.datum363.translatedRoot Elkies28.K28Z007.datum364.translatedRoot
    Elkies28.K28Z007.datum362.exponent Elkies28.K28Z007.datum363.exponent Elkies28.K28Z007.datum364.exponent
    Elkies28.K28Z007.datum362.root Elkies28.K28Z007.datum363.root Elkies28.K28Z007.datum364.root
    54779 54780 54781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum362 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum362 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum362 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum363 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum363 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum363 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum364 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum364 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum364 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142770) =
      [(54779, 2), (54780, 2), (54781, 2)])

/-- Fully split scalar CSR row 142771, above 678901. -/
theorem row_142771 : ordinaryPi (FullData.A.row (142771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678901) := ⟨Elkies28.K28Z007.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142771 : Fin 149155) 678901
    Elkies28.K28Z007.datum368.translatedRoot Elkies28.K28Z007.datum369.translatedRoot Elkies28.K28Z007.datum370.translatedRoot
    Elkies28.K28Z007.datum368.exponent Elkies28.K28Z007.datum369.exponent Elkies28.K28Z007.datum370.exponent
    Elkies28.K28Z007.datum368.root Elkies28.K28Z007.datum369.root Elkies28.K28Z007.datum370.root
    54785 54786 54787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum368 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum368 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum368 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum369 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum369 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum369 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum370 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum370 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum370 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142771) =
      [(54785, 2), (54786, 2), (54787, 2)])

/-- Fully split scalar CSR row 142772, above 678907. -/
theorem row_142772 : ordinaryPi (FullData.A.row (142772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678907) := ⟨Elkies28.K28Z007.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142772 : Fin 149155) 678907
    Elkies28.K28Z007.datum371.translatedRoot Elkies28.K28Z007.datum372.translatedRoot Elkies28.K28Z007.datum373.translatedRoot
    Elkies28.K28Z007.datum371.exponent Elkies28.K28Z007.datum372.exponent Elkies28.K28Z007.datum373.exponent
    Elkies28.K28Z007.datum371.root Elkies28.K28Z007.datum372.root Elkies28.K28Z007.datum373.root
    54788 54789 54790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum371 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum371 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum371 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum372 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum372 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum372 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum373 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum373 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum373 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142772) =
      [(54788, 2), (54789, 2), (54790, 2)])

/-- Fully split scalar CSR row 142773, above 678949. -/
theorem row_142773 : ordinaryPi (FullData.A.row (142773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 678949) := ⟨Elkies28.K28Z007.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142773 : Fin 149155) 678949
    Elkies28.K28Z007.datum375.translatedRoot Elkies28.K28Z007.datum376.translatedRoot Elkies28.K28Z007.datum377.translatedRoot
    Elkies28.K28Z007.datum375.exponent Elkies28.K28Z007.datum376.exponent Elkies28.K28Z007.datum377.exponent
    Elkies28.K28Z007.datum375.root Elkies28.K28Z007.datum376.root Elkies28.K28Z007.datum377.root
    54792 54793 54794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum375 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum375 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum375 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum376 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum376 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum376 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum377 ∈ Elkies28.K28C273.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum377 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum377 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142773) =
      [(54792, 2), (54793, 2), (54794, 2)])

/-- Fully split scalar CSR row 142774, above 679487. -/
theorem row_142774 : ordinaryPi (FullData.A.row (142774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 679487) := ⟨Elkies28.K28Z007.datum402.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142774 : Fin 149155) 679487
    Elkies28.K28Z007.datum402.translatedRoot Elkies28.K28Z007.datum403.translatedRoot Elkies28.K28Z007.datum404.translatedRoot
    Elkies28.K28Z007.datum402.exponent Elkies28.K28Z007.datum403.exponent Elkies28.K28Z007.datum404.exponent
    Elkies28.K28Z007.datum402.root Elkies28.K28Z007.datum403.root Elkies28.K28Z007.datum404.root
    54819 54820 54821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum402 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum402 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum402 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum403 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum403 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum403 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum404 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum404 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum404 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142774) =
      [(54819, 2), (54820, 2), (54821, 2)])

/-- Fully split scalar CSR row 142775, above 679501. -/
theorem row_142775 : ordinaryPi (FullData.A.row (142775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 679501) := ⟨Elkies28.K28Z007.datum405.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142775 : Fin 149155) 679501
    Elkies28.K28Z007.datum405.translatedRoot Elkies28.K28Z007.datum406.translatedRoot Elkies28.K28Z007.datum407.translatedRoot
    Elkies28.K28Z007.datum405.exponent Elkies28.K28Z007.datum406.exponent Elkies28.K28Z007.datum407.exponent
    Elkies28.K28Z007.datum405.root Elkies28.K28Z007.datum406.root Elkies28.K28Z007.datum407.root
    54822 54823 54824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum405 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum405 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum405 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum406 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum406 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum406 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum407 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum407 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum407 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142775) =
      [(54822, 2), (54823, 2), (54824, 2)])

/-- Fully split scalar CSR row 142776, above 679517. -/
theorem row_142776 : ordinaryPi (FullData.A.row (142776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 679517) := ⟨Elkies28.K28Z007.datum408.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142776 : Fin 149155) 679517
    Elkies28.K28Z007.datum408.translatedRoot Elkies28.K28Z007.datum409.translatedRoot Elkies28.K28Z007.datum410.translatedRoot
    Elkies28.K28Z007.datum408.exponent Elkies28.K28Z007.datum409.exponent Elkies28.K28Z007.datum410.exponent
    Elkies28.K28Z007.datum408.root Elkies28.K28Z007.datum409.root Elkies28.K28Z007.datum410.root
    54825 54826 54827
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum408 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum408 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum408 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum409 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum409 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum409 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum410 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum410 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum410 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54827, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142776) =
      [(54825, 2), (54826, 2), (54827, 2)])

/-- Fully split scalar CSR row 142777, above 679531. -/
theorem row_142777 : ordinaryPi (FullData.A.row (142777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 679531) := ⟨Elkies28.K28Z007.datum411.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142777 : Fin 149155) 679531
    Elkies28.K28Z007.datum411.translatedRoot Elkies28.K28Z007.datum412.translatedRoot Elkies28.K28Z007.datum413.translatedRoot
    Elkies28.K28Z007.datum411.exponent Elkies28.K28Z007.datum412.exponent Elkies28.K28Z007.datum413.exponent
    Elkies28.K28Z007.datum411.root Elkies28.K28Z007.datum412.root Elkies28.K28Z007.datum413.root
    54828 54829 54830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum411 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum411 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum411 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum412 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum412 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum412 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum413 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum413 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum413 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142777) =
      [(54828, 2), (54829, 2), (54830, 2)])

/-- Fully split scalar CSR row 142778, above 679607. -/
theorem row_142778 : ordinaryPi (FullData.A.row (142778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 679607) := ⟨Elkies28.K28Z007.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142778 : Fin 149155) 679607
    Elkies28.K28Z007.datum416.translatedRoot Elkies28.K28Z007.datum417.translatedRoot Elkies28.K28Z007.datum418.translatedRoot
    Elkies28.K28Z007.datum416.exponent Elkies28.K28Z007.datum417.exponent Elkies28.K28Z007.datum418.exponent
    Elkies28.K28Z007.datum416.root Elkies28.K28Z007.datum417.root Elkies28.K28Z007.datum418.root
    54833 54834 54835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum416 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum416 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum416 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum417 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum417 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum417 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum418 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum418 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum418 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142778) =
      [(54833, 2), (54834, 2), (54835, 2)])

/-- Fully split scalar CSR row 142779, above 679837. -/
theorem row_142779 : ordinaryPi (FullData.A.row (142779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 679837) := ⟨Elkies28.K28Z007.datum429.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142779 : Fin 149155) 679837
    Elkies28.K28Z007.datum429.translatedRoot Elkies28.K28Z007.datum430.translatedRoot Elkies28.K28Z007.datum431.translatedRoot
    Elkies28.K28Z007.datum429.exponent Elkies28.K28Z007.datum430.exponent Elkies28.K28Z007.datum431.exponent
    Elkies28.K28Z007.datum429.root Elkies28.K28Z007.datum430.root Elkies28.K28Z007.datum431.root
    54846 54847 54848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum429 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum429 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum429 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum430 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum430 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum430 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum431 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum431 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum431 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142779) =
      [(54846, 2), (54847, 2), (54848, 2)])

/-- Fully split scalar CSR row 142780, above 679981. -/
theorem row_142780 : ordinaryPi (FullData.A.row (142780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 679981) := ⟨Elkies28.K28Z007.datum442.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142780 : Fin 149155) 679981
    Elkies28.K28Z007.datum442.translatedRoot Elkies28.K28Z007.datum443.translatedRoot Elkies28.K28Z007.datum444.translatedRoot
    Elkies28.K28Z007.datum442.exponent Elkies28.K28Z007.datum443.exponent Elkies28.K28Z007.datum444.exponent
    Elkies28.K28Z007.datum442.root Elkies28.K28Z007.datum443.root Elkies28.K28Z007.datum444.root
    54859 54860 54861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum442 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum442 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum442 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum443 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum443 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum443 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum444 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum444 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum444 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142780) =
      [(54859, 2), (54860, 2), (54861, 2)])

/-- Fully split scalar CSR row 142781, above 680059. -/
theorem row_142781 : ordinaryPi (FullData.A.row (142781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680059) := ⟨Elkies28.K28Z007.datum449.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142781 : Fin 149155) 680059
    Elkies28.K28Z007.datum449.translatedRoot Elkies28.K28Z007.datum450.translatedRoot Elkies28.K28Z007.datum451.translatedRoot
    Elkies28.K28Z007.datum449.exponent Elkies28.K28Z007.datum450.exponent Elkies28.K28Z007.datum451.exponent
    Elkies28.K28Z007.datum449.root Elkies28.K28Z007.datum450.root Elkies28.K28Z007.datum451.root
    54866 54867 54868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum449 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum449 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum449 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum450 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum450 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum450 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum451 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum451 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum451 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142781) =
      [(54866, 2), (54867, 2), (54868, 2)])

/-- Fully split scalar CSR row 142782, above 680077. -/
theorem row_142782 : ordinaryPi (FullData.A.row (142782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680077) := ⟨Elkies28.K28Z007.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142782 : Fin 149155) 680077
    Elkies28.K28Z007.datum452.translatedRoot Elkies28.K28Z007.datum453.translatedRoot Elkies28.K28Z007.datum454.translatedRoot
    Elkies28.K28Z007.datum452.exponent Elkies28.K28Z007.datum453.exponent Elkies28.K28Z007.datum454.exponent
    Elkies28.K28Z007.datum452.root Elkies28.K28Z007.datum453.root Elkies28.K28Z007.datum454.root
    54869 54870 54871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum452 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum452 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum452 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum453 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum453 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum453 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum454 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum454 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum454 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142782) =
      [(54869, 2), (54870, 2), (54871, 2)])

/-- Fully split scalar CSR row 142783, above 680123. -/
theorem row_142783 : ordinaryPi (FullData.A.row (142783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680123) := ⟨Elkies28.K28Z007.datum457.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142783 : Fin 149155) 680123
    Elkies28.K28Z007.datum457.translatedRoot Elkies28.K28Z007.datum458.translatedRoot Elkies28.K28Z007.datum459.translatedRoot
    Elkies28.K28Z007.datum457.exponent Elkies28.K28Z007.datum458.exponent Elkies28.K28Z007.datum459.exponent
    Elkies28.K28Z007.datum457.root Elkies28.K28Z007.datum458.root Elkies28.K28Z007.datum459.root
    54874 54875 54876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum457 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum457 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum457 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum458 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum458 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum458 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum459 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum459 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum459 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142783) =
      [(54874, 2), (54875, 2), (54876, 2)])

/-- Fully split scalar CSR row 142784, above 680177. -/
theorem row_142784 : ordinaryPi (FullData.A.row (142784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680177) := ⟨Elkies28.K28Z007.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142784 : Fin 149155) 680177
    Elkies28.K28Z007.datum463.translatedRoot Elkies28.K28Z007.datum464.translatedRoot Elkies28.K28Z007.datum465.translatedRoot
    Elkies28.K28Z007.datum463.exponent Elkies28.K28Z007.datum464.exponent Elkies28.K28Z007.datum465.exponent
    Elkies28.K28Z007.datum463.root Elkies28.K28Z007.datum464.root Elkies28.K28Z007.datum465.root
    54880 54881 54882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum463 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum463 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum463 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum464 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum464 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum464 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum465 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum465 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum465 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142784) =
      [(54880, 2), (54881, 2), (54882, 2)])

/-- Fully split scalar CSR row 142785, above 680209. -/
theorem row_142785 : ordinaryPi (FullData.A.row (142785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680209) := ⟨Elkies28.K28Z007.datum467.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142785 : Fin 149155) 680209
    Elkies28.K28Z007.datum467.translatedRoot Elkies28.K28Z007.datum468.translatedRoot Elkies28.K28Z007.datum469.translatedRoot
    Elkies28.K28Z007.datum467.exponent Elkies28.K28Z007.datum468.exponent Elkies28.K28Z007.datum469.exponent
    Elkies28.K28Z007.datum467.root Elkies28.K28Z007.datum468.root Elkies28.K28Z007.datum469.root
    54884 54885 54886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum467 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum467 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum467 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum468 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum468 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum468 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum469 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum469 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum469 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142785) =
      [(54884, 2), (54885, 2), (54886, 2)])

/-- Fully split scalar CSR row 142786, above 680213. -/
theorem row_142786 : ordinaryPi (FullData.A.row (142786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680213) := ⟨Elkies28.K28Z007.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142786 : Fin 149155) 680213
    Elkies28.K28Z007.datum470.translatedRoot Elkies28.K28Z007.datum471.translatedRoot Elkies28.K28Z007.datum472.translatedRoot
    Elkies28.K28Z007.datum470.exponent Elkies28.K28Z007.datum471.exponent Elkies28.K28Z007.datum472.exponent
    Elkies28.K28Z007.datum470.root Elkies28.K28Z007.datum471.root Elkies28.K28Z007.datum472.root
    54887 54888 54889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum470 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum470 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum470 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum471 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum471 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum471 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum472 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum472 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum472 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142786) =
      [(54887, 2), (54888, 2), (54889, 2)])

/-- Fully split scalar CSR row 142787, above 680263. -/
theorem row_142787 : ordinaryPi (FullData.A.row (142787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680263) := ⟨Elkies28.K28Z007.datum475.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142787 : Fin 149155) 680263
    Elkies28.K28Z007.datum475.translatedRoot Elkies28.K28Z007.datum476.translatedRoot Elkies28.K28Z007.datum477.translatedRoot
    Elkies28.K28Z007.datum475.exponent Elkies28.K28Z007.datum476.exponent Elkies28.K28Z007.datum477.exponent
    Elkies28.K28Z007.datum475.root Elkies28.K28Z007.datum476.root Elkies28.K28Z007.datum477.root
    54892 54893 54894
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum475 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum475 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum475 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum476 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum476 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum476 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum477 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum477 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum477 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54894, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142787) =
      [(54892, 2), (54893, 2), (54894, 2)])

/-- Fully split scalar CSR row 142788, above 680341. -/
theorem row_142788 : ordinaryPi (FullData.A.row (142788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680341) := ⟨Elkies28.K28Z007.datum482.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142788 : Fin 149155) 680341
    Elkies28.K28Z007.datum482.translatedRoot Elkies28.K28Z007.datum483.translatedRoot Elkies28.K28Z007.datum484.translatedRoot
    Elkies28.K28Z007.datum482.exponent Elkies28.K28Z007.datum483.exponent Elkies28.K28Z007.datum484.exponent
    Elkies28.K28Z007.datum482.root Elkies28.K28Z007.datum483.root Elkies28.K28Z007.datum484.root
    54899 54900 54901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum482 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum482 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum482 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum483 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum483 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum483 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum484 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum484 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum484 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142788) =
      [(54899, 2), (54900, 2), (54901, 2)])

/-- Fully split scalar CSR row 142789, above 680377. -/
theorem row_142789 : ordinaryPi (FullData.A.row (142789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680377) := ⟨Elkies28.K28Z007.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142789 : Fin 149155) 680377
    Elkies28.K28Z007.datum485.translatedRoot Elkies28.K28Z007.datum486.translatedRoot Elkies28.K28Z007.datum487.translatedRoot
    Elkies28.K28Z007.datum485.exponent Elkies28.K28Z007.datum486.exponent Elkies28.K28Z007.datum487.exponent
    Elkies28.K28Z007.datum485.root Elkies28.K28Z007.datum486.root Elkies28.K28Z007.datum487.root
    54902 54903 54904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum485 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum485 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum485 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum486 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum486 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum486 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum487 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum487 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum487 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142789) =
      [(54902, 2), (54903, 2), (54904, 2)])

/-- Fully split scalar CSR row 142790, above 680507. -/
theorem row_142790 : ordinaryPi (FullData.A.row (142790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680507) := ⟨Elkies28.K28Z007.datum496.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142790 : Fin 149155) 680507
    Elkies28.K28Z007.datum496.translatedRoot Elkies28.K28Z007.datum497.translatedRoot Elkies28.K28Z007.datum498.translatedRoot
    Elkies28.K28Z007.datum496.exponent Elkies28.K28Z007.datum497.exponent Elkies28.K28Z007.datum498.exponent
    Elkies28.K28Z007.datum496.root Elkies28.K28Z007.datum497.root Elkies28.K28Z007.datum498.root
    54913 54914 54915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum496 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum496 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum496 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum497 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum497 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum497 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum498 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum498 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum498 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142790) =
      [(54913, 2), (54914, 2), (54915, 2)])

/-- Fully split scalar CSR row 142791, above 680509. -/
theorem row_142791 : ordinaryPi (FullData.A.row (142791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680509) := ⟨Elkies28.K28Z007.datum499.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142791 : Fin 149155) 680509
    Elkies28.K28Z007.datum499.translatedRoot Elkies28.K28Z007.datum500.translatedRoot Elkies28.K28Z007.datum501.translatedRoot
    Elkies28.K28Z007.datum499.exponent Elkies28.K28Z007.datum500.exponent Elkies28.K28Z007.datum501.exponent
    Elkies28.K28Z007.datum499.root Elkies28.K28Z007.datum500.root Elkies28.K28Z007.datum501.root
    54916 54917 54918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum499 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum499 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum499 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum500 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum500 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum500 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum501 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum501 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum501 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142791) =
      [(54916, 2), (54917, 2), (54918, 2)])

/-- Fully split scalar CSR row 142792, above 680569. -/
theorem row_142792 : ordinaryPi (FullData.A.row (142792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680569) := ⟨Elkies28.K28Z007.datum503.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142792 : Fin 149155) 680569
    Elkies28.K28Z007.datum503.translatedRoot Elkies28.K28Z007.datum504.translatedRoot Elkies28.K28Z007.datum505.translatedRoot
    Elkies28.K28Z007.datum503.exponent Elkies28.K28Z007.datum504.exponent Elkies28.K28Z007.datum505.exponent
    Elkies28.K28Z007.datum503.root Elkies28.K28Z007.datum504.root Elkies28.K28Z007.datum505.root
    54920 54921 54922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum503 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum503 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum503 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum504 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum504 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum504 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum505 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum505 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum505 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142792) =
      [(54920, 2), (54921, 2), (54922, 2)])

/-- Fully split scalar CSR row 142793, above 680681. -/
theorem row_142793 : ordinaryPi (FullData.A.row (142793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680681) := ⟨Elkies28.K28Z007.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142793 : Fin 149155) 680681
    Elkies28.K28Z007.datum510.translatedRoot Elkies28.K28Z007.datum511.translatedRoot Elkies28.K28Z007.datum512.translatedRoot
    Elkies28.K28Z007.datum510.exponent Elkies28.K28Z007.datum511.exponent Elkies28.K28Z007.datum512.exponent
    Elkies28.K28Z007.datum510.root Elkies28.K28Z007.datum511.root Elkies28.K28Z007.datum512.root
    54927 54928 54929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum510 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum510 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum510 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum511 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum511 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum511 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum512 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum512 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum512 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142793) =
      [(54927, 2), (54928, 2), (54929, 2)])

/-- Fully split scalar CSR row 142794, above 680809. -/
theorem row_142794 : ordinaryPi (FullData.A.row (142794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680809) := ⟨Elkies28.K28Z007.datum517.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142794 : Fin 149155) 680809
    Elkies28.K28Z007.datum517.translatedRoot Elkies28.K28Z007.datum518.translatedRoot Elkies28.K28Z007.datum519.translatedRoot
    Elkies28.K28Z007.datum517.exponent Elkies28.K28Z007.datum518.exponent Elkies28.K28Z007.datum519.exponent
    Elkies28.K28Z007.datum517.root Elkies28.K28Z007.datum518.root Elkies28.K28Z007.datum519.root
    54934 54935 54936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum517 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum517 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum517 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum518 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum518 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum518 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum519 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum519 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum519 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142794) =
      [(54934, 2), (54935, 2), (54936, 2)])

/-- Fully split scalar CSR row 142795, above 680879. -/
theorem row_142795 : ordinaryPi (FullData.A.row (142795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 680879) := ⟨Elkies28.K28Z007.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142795 : Fin 149155) 680879
    Elkies28.K28Z007.datum522.translatedRoot Elkies28.K28Z007.datum523.translatedRoot Elkies28.K28Z007.datum524.translatedRoot
    Elkies28.K28Z007.datum522.exponent Elkies28.K28Z007.datum523.exponent Elkies28.K28Z007.datum524.exponent
    Elkies28.K28Z007.datum522.root Elkies28.K28Z007.datum523.root Elkies28.K28Z007.datum524.root
    54939 54940 54941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum522 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum522 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum522 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum523 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum523 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum523 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum524 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum524 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum524 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142795) =
      [(54939, 2), (54940, 2), (54941, 2)])

/-- Fully split scalar CSR row 142796, above 681137. -/
theorem row_142796 : ordinaryPi (FullData.A.row (142796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681137) := ⟨Elkies28.K28Z007.datum536.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142796 : Fin 149155) 681137
    Elkies28.K28Z007.datum536.translatedRoot Elkies28.K28Z007.datum537.translatedRoot Elkies28.K28Z007.datum538.translatedRoot
    Elkies28.K28Z007.datum536.exponent Elkies28.K28Z007.datum537.exponent Elkies28.K28Z007.datum538.exponent
    Elkies28.K28Z007.datum536.root Elkies28.K28Z007.datum537.root Elkies28.K28Z007.datum538.root
    54953 54954 54955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum536 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum536 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum536 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum537 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum537 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum537 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum538 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum538 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum538 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142796) =
      [(54953, 2), (54954, 2), (54955, 2)])

/-- Fully split scalar CSR row 142797, above 681221. -/
theorem row_142797 : ordinaryPi (FullData.A.row (142797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681221) := ⟨Elkies28.K28Z007.datum541.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142797 : Fin 149155) 681221
    Elkies28.K28Z007.datum541.translatedRoot Elkies28.K28Z007.datum542.translatedRoot Elkies28.K28Z007.datum543.translatedRoot
    Elkies28.K28Z007.datum541.exponent Elkies28.K28Z007.datum542.exponent Elkies28.K28Z007.datum543.exponent
    Elkies28.K28Z007.datum541.root Elkies28.K28Z007.datum542.root Elkies28.K28Z007.datum543.root
    54958 54959 54960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum541 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum541 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum541 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum542 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum542 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum542 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum543 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum543 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum543 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142797) =
      [(54958, 2), (54959, 2), (54960, 2)])

/-- Fully split scalar CSR row 142798, above 681311. -/
theorem row_142798 : ordinaryPi (FullData.A.row (142798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681311) := ⟨Elkies28.K28Z007.datum546.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142798 : Fin 149155) 681311
    Elkies28.K28Z007.datum546.translatedRoot Elkies28.K28Z007.datum547.translatedRoot Elkies28.K28Z007.datum548.translatedRoot
    Elkies28.K28Z007.datum546.exponent Elkies28.K28Z007.datum547.exponent Elkies28.K28Z007.datum548.exponent
    Elkies28.K28Z007.datum546.root Elkies28.K28Z007.datum547.root Elkies28.K28Z007.datum548.root
    54963 54964 54965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum546 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum546 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum546 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum547 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum547 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum547 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum548 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum548 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum548 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142798) =
      [(54963, 2), (54964, 2), (54965, 2)])

/-- Fully split scalar CSR row 142799, above 681487. -/
theorem row_142799 : ordinaryPi (FullData.A.row (142799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681487) := ⟨Elkies28.K28Z007.datum554.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142799 : Fin 149155) 681487
    Elkies28.K28Z007.datum554.translatedRoot Elkies28.K28Z007.datum555.translatedRoot Elkies28.K28Z007.datum556.translatedRoot
    Elkies28.K28Z007.datum554.exponent Elkies28.K28Z007.datum555.exponent Elkies28.K28Z007.datum556.exponent
    Elkies28.K28Z007.datum554.root Elkies28.K28Z007.datum555.root Elkies28.K28Z007.datum556.root
    54971 54972 54973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum554 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum554 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum554 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum555 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum555 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum555 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum556 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum556 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum556 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142799) =
      [(54971, 2), (54972, 2), (54973, 2)])

/-- Fully split scalar CSR row 142800, above 681557. -/
theorem row_142800 : ordinaryPi (FullData.A.row (142800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681557) := ⟨Elkies28.K28Z007.datum560.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142800 : Fin 149155) 681557
    Elkies28.K28Z007.datum560.translatedRoot Elkies28.K28Z007.datum561.translatedRoot Elkies28.K28Z007.datum562.translatedRoot
    Elkies28.K28Z007.datum560.exponent Elkies28.K28Z007.datum561.exponent Elkies28.K28Z007.datum562.exponent
    Elkies28.K28Z007.datum560.root Elkies28.K28Z007.datum561.root Elkies28.K28Z007.datum562.root
    54977 54978 54979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum560 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum560 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum560 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum561 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum561 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum561 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum562 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum562 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum562 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142800) =
      [(54977, 2), (54978, 2), (54979, 2)])

/-- Fully split scalar CSR row 142801, above 681589. -/
theorem row_142801 : ordinaryPi (FullData.A.row (142801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681589) := ⟨Elkies28.K28Z007.datum563.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142801 : Fin 149155) 681589
    Elkies28.K28Z007.datum563.translatedRoot Elkies28.K28Z007.datum564.translatedRoot Elkies28.K28Z007.datum565.translatedRoot
    Elkies28.K28Z007.datum563.exponent Elkies28.K28Z007.datum564.exponent Elkies28.K28Z007.datum565.exponent
    Elkies28.K28Z007.datum563.root Elkies28.K28Z007.datum564.root Elkies28.K28Z007.datum565.root
    54980 54981 54982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum563 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum563 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum563 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum564 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum564 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum564 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum565 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum565 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum565 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142801) =
      [(54980, 2), (54981, 2), (54982, 2)])

/-- Fully split scalar CSR row 142802, above 681613. -/
theorem row_142802 : ordinaryPi (FullData.A.row (142802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681613) := ⟨Elkies28.K28Z007.datum566.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142802 : Fin 149155) 681613
    Elkies28.K28Z007.datum566.translatedRoot Elkies28.K28Z007.datum567.translatedRoot Elkies28.K28Z007.datum568.translatedRoot
    Elkies28.K28Z007.datum566.exponent Elkies28.K28Z007.datum567.exponent Elkies28.K28Z007.datum568.exponent
    Elkies28.K28Z007.datum566.root Elkies28.K28Z007.datum567.root Elkies28.K28Z007.datum568.root
    54983 54984 54985
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum566 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum566 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum566 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum567 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum567 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum567 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum568 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum568 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum568 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54985, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142802) =
      [(54983, 2), (54984, 2), (54985, 2)])

/-- Fully split scalar CSR row 142803, above 681647. -/
theorem row_142803 : ordinaryPi (FullData.A.row (142803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681647) := ⟨Elkies28.K28Z007.datum570.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142803 : Fin 149155) 681647
    Elkies28.K28Z007.datum570.translatedRoot Elkies28.K28Z007.datum571.translatedRoot Elkies28.K28Z007.datum572.translatedRoot
    Elkies28.K28Z007.datum570.exponent Elkies28.K28Z007.datum571.exponent Elkies28.K28Z007.datum572.exponent
    Elkies28.K28Z007.datum570.root Elkies28.K28Z007.datum571.root Elkies28.K28Z007.datum572.root
    54987 54988 54989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum570 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum570 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum570 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum571 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum571 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum571 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum572 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum572 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum572 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142803) =
      [(54987, 2), (54988, 2), (54989, 2)])

/-- Fully split scalar CSR row 142804, above 681673. -/
theorem row_142804 : ordinaryPi (FullData.A.row (142804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681673) := ⟨Elkies28.K28Z007.datum573.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142804 : Fin 149155) 681673
    Elkies28.K28Z007.datum573.translatedRoot Elkies28.K28Z007.datum574.translatedRoot Elkies28.K28Z007.datum575.translatedRoot
    Elkies28.K28Z007.datum573.exponent Elkies28.K28Z007.datum574.exponent Elkies28.K28Z007.datum575.exponent
    Elkies28.K28Z007.datum573.root Elkies28.K28Z007.datum574.root Elkies28.K28Z007.datum575.root
    54990 54991 54992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum573 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum573 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum573 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum574 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum574 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum574 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum575 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum575 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum575 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142804) =
      [(54990, 2), (54991, 2), (54992, 2)])

/-- Fully split scalar CSR row 142805, above 681809. -/
theorem row_142805 : ordinaryPi (FullData.A.row (142805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681809) := ⟨Elkies28.K28Z007.datum580.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142805 : Fin 149155) 681809
    Elkies28.K28Z007.datum580.translatedRoot Elkies28.K28Z007.datum581.translatedRoot Elkies28.K28Z007.datum582.translatedRoot
    Elkies28.K28Z007.datum580.exponent Elkies28.K28Z007.datum581.exponent Elkies28.K28Z007.datum582.exponent
    Elkies28.K28Z007.datum580.root Elkies28.K28Z007.datum581.root Elkies28.K28Z007.datum582.root
    54997 54998 54999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum580 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum580 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum580 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum581 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum581 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum581 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum582 ∈ Elkies28.K28C274.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum582 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum582 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨54999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142805) =
      [(54997, 2), (54998, 2), (54999, 2)])

/-- Fully split scalar CSR row 142806, above 681883. -/
theorem row_142806 : ordinaryPi (FullData.A.row (142806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681883) := ⟨Elkies28.K28Z007.datum585.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142806 : Fin 149155) 681883
    Elkies28.K28Z007.datum585.translatedRoot Elkies28.K28Z007.datum586.translatedRoot Elkies28.K28Z007.datum587.translatedRoot
    Elkies28.K28Z007.datum585.exponent Elkies28.K28Z007.datum586.exponent Elkies28.K28Z007.datum587.exponent
    Elkies28.K28Z007.datum585.root Elkies28.K28Z007.datum586.root Elkies28.K28Z007.datum587.root
    55002 55003 55004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum585 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum585 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum585 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum586 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum586 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum586 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum587 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum587 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum587 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142806) =
      [(55002, 2), (55003, 2), (55004, 2)])

/-- Fully split scalar CSR row 142807, above 681949. -/
theorem row_142807 : ordinaryPi (FullData.A.row (142807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681949) := ⟨Elkies28.K28Z007.datum592.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142807 : Fin 149155) 681949
    Elkies28.K28Z007.datum592.translatedRoot Elkies28.K28Z007.datum593.translatedRoot Elkies28.K28Z007.datum594.translatedRoot
    Elkies28.K28Z007.datum592.exponent Elkies28.K28Z007.datum593.exponent Elkies28.K28Z007.datum594.exponent
    Elkies28.K28Z007.datum592.root Elkies28.K28Z007.datum593.root Elkies28.K28Z007.datum594.root
    55009 55010 55011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum592 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum592 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum592 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum593 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum593 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum593 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum594 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum594 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum594 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142807) =
      [(55009, 2), (55010, 2), (55011, 2)])

/-- Fully split scalar CSR row 142808, above 681979. -/
theorem row_142808 : ordinaryPi (FullData.A.row (142808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681979) := ⟨Elkies28.K28Z007.datum596.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142808 : Fin 149155) 681979
    Elkies28.K28Z007.datum596.translatedRoot Elkies28.K28Z007.datum597.translatedRoot Elkies28.K28Z007.datum598.translatedRoot
    Elkies28.K28Z007.datum596.exponent Elkies28.K28Z007.datum597.exponent Elkies28.K28Z007.datum598.exponent
    Elkies28.K28Z007.datum596.root Elkies28.K28Z007.datum597.root Elkies28.K28Z007.datum598.root
    55013 55014 55015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum596 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum596 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum596 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum597 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum597 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum597 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum598 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum598 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum598 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142808) =
      [(55013, 2), (55014, 2), (55015, 2)])

/-- Fully split scalar CSR row 142809, above 681983. -/
theorem row_142809 : ordinaryPi (FullData.A.row (142809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 681983) := ⟨Elkies28.K28Z007.datum599.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142809 : Fin 149155) 681983
    Elkies28.K28Z007.datum599.translatedRoot Elkies28.K28Z007.datum600.translatedRoot Elkies28.K28Z007.datum601.translatedRoot
    Elkies28.K28Z007.datum599.exponent Elkies28.K28Z007.datum600.exponent Elkies28.K28Z007.datum601.exponent
    Elkies28.K28Z007.datum599.root Elkies28.K28Z007.datum600.root Elkies28.K28Z007.datum601.root
    55016 55017 55018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum599 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum599 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum599 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum600 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum600 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum600 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum601 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum601 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum601 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142809) =
      [(55016, 2), (55017, 2), (55018, 2)])

/-- Fully split scalar CSR row 142810, above 682079. -/
theorem row_142810 : ordinaryPi (FullData.A.row (142810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 682079) := ⟨Elkies28.K28Z007.datum603.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142810 : Fin 149155) 682079
    Elkies28.K28Z007.datum603.translatedRoot Elkies28.K28Z007.datum604.translatedRoot Elkies28.K28Z007.datum605.translatedRoot
    Elkies28.K28Z007.datum603.exponent Elkies28.K28Z007.datum604.exponent Elkies28.K28Z007.datum605.exponent
    Elkies28.K28Z007.datum603.root Elkies28.K28Z007.datum604.root Elkies28.K28Z007.datum605.root
    55020 55021 55022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum603 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum603 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum603 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum604 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum604 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum604 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum605 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum605 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum605 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142810) =
      [(55020, 2), (55021, 2), (55022, 2)])

/-- Fully split scalar CSR row 142811, above 682307. -/
theorem row_142811 : ordinaryPi (FullData.A.row (142811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 682307) := ⟨Elkies28.K28Z007.datum618.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142811 : Fin 149155) 682307
    Elkies28.K28Z007.datum618.translatedRoot Elkies28.K28Z007.datum619.translatedRoot Elkies28.K28Z007.datum620.translatedRoot
    Elkies28.K28Z007.datum618.exponent Elkies28.K28Z007.datum619.exponent Elkies28.K28Z007.datum620.exponent
    Elkies28.K28Z007.datum618.root Elkies28.K28Z007.datum619.root Elkies28.K28Z007.datum620.root
    55035 55036 55037
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum618 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum618 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum618 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum619 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum619 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum619 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum620 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum620 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum620 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55037, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142811) =
      [(55035, 2), (55036, 2), (55037, 2)])

/-- Fully split scalar CSR row 142812, above 682373. -/
theorem row_142812 : ordinaryPi (FullData.A.row (142812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 682373) := ⟨Elkies28.K28Z007.datum625.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142812 : Fin 149155) 682373
    Elkies28.K28Z007.datum625.translatedRoot Elkies28.K28Z007.datum626.translatedRoot Elkies28.K28Z007.datum627.translatedRoot
    Elkies28.K28Z007.datum625.exponent Elkies28.K28Z007.datum626.exponent Elkies28.K28Z007.datum627.exponent
    Elkies28.K28Z007.datum625.root Elkies28.K28Z007.datum626.root Elkies28.K28Z007.datum627.root
    55042 55043 55044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum625 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum625 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum625 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum626 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum626 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum626 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum627 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum627 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum627 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142812) =
      [(55042, 2), (55043, 2), (55044, 2)])

/-- Fully split scalar CSR row 142813, above 682417. -/
theorem row_142813 : ordinaryPi (FullData.A.row (142813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 682417) := ⟨Elkies28.K28Z007.datum628.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142813 : Fin 149155) 682417
    Elkies28.K28Z007.datum628.translatedRoot Elkies28.K28Z007.datum629.translatedRoot Elkies28.K28Z007.datum630.translatedRoot
    Elkies28.K28Z007.datum628.exponent Elkies28.K28Z007.datum629.exponent Elkies28.K28Z007.datum630.exponent
    Elkies28.K28Z007.datum628.root Elkies28.K28Z007.datum629.root Elkies28.K28Z007.datum630.root
    55045 55046 55047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum628 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum628 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum628 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum629 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum629 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum629 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum630 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum630 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum630 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142813) =
      [(55045, 2), (55046, 2), (55047, 2)])

/-- Fully split scalar CSR row 142814, above 682421. -/
theorem row_142814 : ordinaryPi (FullData.A.row (142814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 682421) := ⟨Elkies28.K28Z007.datum631.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142814 : Fin 149155) 682421
    Elkies28.K28Z007.datum631.translatedRoot Elkies28.K28Z007.datum632.translatedRoot Elkies28.K28Z007.datum633.translatedRoot
    Elkies28.K28Z007.datum631.exponent Elkies28.K28Z007.datum632.exponent Elkies28.K28Z007.datum633.exponent
    Elkies28.K28Z007.datum631.root Elkies28.K28Z007.datum632.root Elkies28.K28Z007.datum633.root
    55048 55049 55050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum631 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum631 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum631 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum632 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum632 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum632 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum633 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum633 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum633 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142814) =
      [(55048, 2), (55049, 2), (55050, 2)])

/-- Fully split scalar CSR row 142815, above 682427. -/
theorem row_142815 : ordinaryPi (FullData.A.row (142815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 682427) := ⟨Elkies28.K28Z007.datum634.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142815 : Fin 149155) 682427
    Elkies28.K28Z007.datum634.translatedRoot Elkies28.K28Z007.datum635.translatedRoot Elkies28.K28Z007.datum636.translatedRoot
    Elkies28.K28Z007.datum634.exponent Elkies28.K28Z007.datum635.exponent Elkies28.K28Z007.datum636.exponent
    Elkies28.K28Z007.datum634.root Elkies28.K28Z007.datum635.root Elkies28.K28Z007.datum636.root
    55051 55052 55053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum634 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum634 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum634 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum635 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum635 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum635 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum636 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum636 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum636 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142815) =
      [(55051, 2), (55052, 2), (55053, 2)])

/-- Fully split scalar CSR row 142816, above 682489. -/
theorem row_142816 : ordinaryPi (FullData.A.row (142816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 682489) := ⟨Elkies28.K28Z007.datum640.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142816 : Fin 149155) 682489
    Elkies28.K28Z007.datum640.translatedRoot Elkies28.K28Z007.datum641.translatedRoot Elkies28.K28Z007.datum642.translatedRoot
    Elkies28.K28Z007.datum640.exponent Elkies28.K28Z007.datum641.exponent Elkies28.K28Z007.datum642.exponent
    Elkies28.K28Z007.datum640.root Elkies28.K28Z007.datum641.root Elkies28.K28Z007.datum642.root
    55057 55058 55059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum640 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum640 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum640 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum641 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum641 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum641 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum642 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum642 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum642 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142816) =
      [(55057, 2), (55058, 2), (55059, 2)])

/-- Fully split scalar CSR row 142817, above 682531. -/
theorem row_142817 : ordinaryPi (FullData.A.row (142817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 682531) := ⟨Elkies28.K28Z007.datum644.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142817 : Fin 149155) 682531
    Elkies28.K28Z007.datum644.translatedRoot Elkies28.K28Z007.datum645.translatedRoot Elkies28.K28Z007.datum646.translatedRoot
    Elkies28.K28Z007.datum644.exponent Elkies28.K28Z007.datum645.exponent Elkies28.K28Z007.datum646.exponent
    Elkies28.K28Z007.datum644.root Elkies28.K28Z007.datum645.root Elkies28.K28Z007.datum646.root
    55061 55062 55063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum644 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum644 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum644 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum645 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum645 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum645 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum646 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum646 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum646 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142817) =
      [(55061, 2), (55062, 2), (55063, 2)])

/-- Fully split scalar CSR row 142818, above 682547. -/
theorem row_142818 : ordinaryPi (FullData.A.row (142818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 682547) := ⟨Elkies28.K28Z007.datum647.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142818 : Fin 149155) 682547
    Elkies28.K28Z007.datum647.translatedRoot Elkies28.K28Z007.datum648.translatedRoot Elkies28.K28Z007.datum649.translatedRoot
    Elkies28.K28Z007.datum647.exponent Elkies28.K28Z007.datum648.exponent Elkies28.K28Z007.datum649.exponent
    Elkies28.K28Z007.datum647.root Elkies28.K28Z007.datum648.root Elkies28.K28Z007.datum649.root
    55064 55065 55066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum647 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum647 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum647 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum648 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum648 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum648 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum649 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum649 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum649 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142818) =
      [(55064, 2), (55065, 2), (55066, 2)])

/-- Fully split scalar CSR row 142819, above 682607. -/
theorem row_142819 : ordinaryPi (FullData.A.row (142819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 682607) := ⟨Elkies28.K28Z007.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142819 : Fin 149155) 682607
    Elkies28.K28Z007.datum650.translatedRoot Elkies28.K28Z007.datum651.translatedRoot Elkies28.K28Z007.datum652.translatedRoot
    Elkies28.K28Z007.datum650.exponent Elkies28.K28Z007.datum651.exponent Elkies28.K28Z007.datum652.exponent
    Elkies28.K28Z007.datum650.root Elkies28.K28Z007.datum651.root Elkies28.K28Z007.datum652.root
    55067 55068 55069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum650 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum650 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum650 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum651 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum651 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum651 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum652 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum652 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum652 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142819) =
      [(55067, 2), (55068, 2), (55069, 2)])

/-- Fully split scalar CSR row 142820, above 682789. -/
theorem row_142820 : ordinaryPi (FullData.A.row (142820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 682789) := ⟨Elkies28.K28Z007.datum661.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142820 : Fin 149155) 682789
    Elkies28.K28Z007.datum661.translatedRoot Elkies28.K28Z007.datum662.translatedRoot Elkies28.K28Z007.datum663.translatedRoot
    Elkies28.K28Z007.datum661.exponent Elkies28.K28Z007.datum662.exponent Elkies28.K28Z007.datum663.exponent
    Elkies28.K28Z007.datum661.root Elkies28.K28Z007.datum662.root Elkies28.K28Z007.datum663.root
    55078 55079 55080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum661 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum661 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum661 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum662 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum662 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum662 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum663 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum663 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum663 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142820) =
      [(55078, 2), (55079, 2), (55080, 2)])

/-- Fully split scalar CSR row 142821, above 683149. -/
theorem row_142821 : ordinaryPi (FullData.A.row (142821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 683149) := ⟨Elkies28.K28Z007.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142821 : Fin 149155) 683149
    Elkies28.K28Z007.datum674.translatedRoot Elkies28.K28Z007.datum675.translatedRoot Elkies28.K28Z007.datum676.translatedRoot
    Elkies28.K28Z007.datum674.exponent Elkies28.K28Z007.datum675.exponent Elkies28.K28Z007.datum676.exponent
    Elkies28.K28Z007.datum674.root Elkies28.K28Z007.datum675.root Elkies28.K28Z007.datum676.root
    55091 55092 55093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum674 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum674 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum674 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum675 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum675 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum675 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum676 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum676 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum676 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142821) =
      [(55091, 2), (55092, 2), (55093, 2)])

/-- Fully split scalar CSR row 142822, above 683341. -/
theorem row_142822 : ordinaryPi (FullData.A.row (142822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 683341) := ⟨Elkies28.K28Z007.datum682.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142822 : Fin 149155) 683341
    Elkies28.K28Z007.datum682.translatedRoot Elkies28.K28Z007.datum683.translatedRoot Elkies28.K28Z007.datum684.translatedRoot
    Elkies28.K28Z007.datum682.exponent Elkies28.K28Z007.datum683.exponent Elkies28.K28Z007.datum684.exponent
    Elkies28.K28Z007.datum682.root Elkies28.K28Z007.datum683.root Elkies28.K28Z007.datum684.root
    55099 55100 55101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum682 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum682 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum682 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum683 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum683 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum683 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum684 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum684 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum684 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142822) =
      [(55099, 2), (55100, 2), (55101, 2)])

/-- Fully split scalar CSR row 142823, above 683407. -/
theorem row_142823 : ordinaryPi (FullData.A.row (142823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 683407) := ⟨Elkies28.K28Z007.datum688.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142823 : Fin 149155) 683407
    Elkies28.K28Z007.datum688.translatedRoot Elkies28.K28Z007.datum689.translatedRoot Elkies28.K28Z007.datum690.translatedRoot
    Elkies28.K28Z007.datum688.exponent Elkies28.K28Z007.datum689.exponent Elkies28.K28Z007.datum690.exponent
    Elkies28.K28Z007.datum688.root Elkies28.K28Z007.datum689.root Elkies28.K28Z007.datum690.root
    55105 55106 55107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum688 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum688 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum688 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum689 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum689 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum689 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum690 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum690 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum690 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142823) =
      [(55105, 2), (55106, 2), (55107, 2)])

/-- Fully split scalar CSR row 142824, above 683471. -/
theorem row_142824 : ordinaryPi (FullData.A.row (142824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 683471) := ⟨Elkies28.K28Z007.datum693.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142824 : Fin 149155) 683471
    Elkies28.K28Z007.datum693.translatedRoot Elkies28.K28Z007.datum694.translatedRoot Elkies28.K28Z007.datum695.translatedRoot
    Elkies28.K28Z007.datum693.exponent Elkies28.K28Z007.datum694.exponent Elkies28.K28Z007.datum695.exponent
    Elkies28.K28Z007.datum693.root Elkies28.K28Z007.datum694.root Elkies28.K28Z007.datum695.root
    55110 55111 55112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum693 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum693 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum693 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum694 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum694 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum694 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum695 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum695 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum695 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142824) =
      [(55110, 2), (55111, 2), (55112, 2)])

/-- Fully split scalar CSR row 142825, above 683477. -/
theorem row_142825 : ordinaryPi (FullData.A.row (142825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 683477) := ⟨Elkies28.K28Z007.datum696.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142825 : Fin 149155) 683477
    Elkies28.K28Z007.datum696.translatedRoot Elkies28.K28Z007.datum697.translatedRoot Elkies28.K28Z007.datum698.translatedRoot
    Elkies28.K28Z007.datum696.exponent Elkies28.K28Z007.datum697.exponent Elkies28.K28Z007.datum698.exponent
    Elkies28.K28Z007.datum696.root Elkies28.K28Z007.datum697.root Elkies28.K28Z007.datum698.root
    55113 55114 55115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum696 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum696 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum696 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum697 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum697 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum697 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum698 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum698 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum698 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142825) =
      [(55113, 2), (55114, 2), (55115, 2)])

/-- Fully split scalar CSR row 142826, above 683483. -/
theorem row_142826 : ordinaryPi (FullData.A.row (142826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 683483) := ⟨Elkies28.K28Z007.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142826 : Fin 149155) 683483
    Elkies28.K28Z007.datum699.translatedRoot Elkies28.K28Z007.datum700.translatedRoot Elkies28.K28Z007.datum701.translatedRoot
    Elkies28.K28Z007.datum699.exponent Elkies28.K28Z007.datum700.exponent Elkies28.K28Z007.datum701.exponent
    Elkies28.K28Z007.datum699.root Elkies28.K28Z007.datum700.root Elkies28.K28Z007.datum701.root
    55116 55117 55118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum699 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum699 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum699 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum700 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum700 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum700 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum701 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum701 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum701 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142826) =
      [(55116, 2), (55117, 2), (55118, 2)])

/-- Fully split scalar CSR row 142827, above 683807. -/
theorem row_142827 : ordinaryPi (FullData.A.row (142827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 683807) := ⟨Elkies28.K28Z007.datum716.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142827 : Fin 149155) 683807
    Elkies28.K28Z007.datum716.translatedRoot Elkies28.K28Z007.datum717.translatedRoot Elkies28.K28Z007.datum718.translatedRoot
    Elkies28.K28Z007.datum716.exponent Elkies28.K28Z007.datum717.exponent Elkies28.K28Z007.datum718.exponent
    Elkies28.K28Z007.datum716.root Elkies28.K28Z007.datum717.root Elkies28.K28Z007.datum718.root
    55133 55134 55135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum716 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum716 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum716 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum717 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum717 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum717 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum718 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum718 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum718 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142827) =
      [(55133, 2), (55134, 2), (55135, 2)])

/-- Fully split scalar CSR row 142828, above 683819. -/
theorem row_142828 : ordinaryPi (FullData.A.row (142828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 683819) := ⟨Elkies28.K28Z007.datum719.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142828 : Fin 149155) 683819
    Elkies28.K28Z007.datum719.translatedRoot Elkies28.K28Z007.datum720.translatedRoot Elkies28.K28Z007.datum721.translatedRoot
    Elkies28.K28Z007.datum719.exponent Elkies28.K28Z007.datum720.exponent Elkies28.K28Z007.datum721.exponent
    Elkies28.K28Z007.datum719.root Elkies28.K28Z007.datum720.root Elkies28.K28Z007.datum721.root
    55136 55137 55138
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum719 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum719 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum719 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum720 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum720 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum720 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum721 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum721 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum721 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55138, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142828) =
      [(55136, 2), (55137, 2), (55138, 2)])

/-- Fully split scalar CSR row 142829, above 683863. -/
theorem row_142829 : ordinaryPi (FullData.A.row (142829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 683863) := ⟨Elkies28.K28Z007.datum727.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142829 : Fin 149155) 683863
    Elkies28.K28Z007.datum727.translatedRoot Elkies28.K28Z007.datum728.translatedRoot Elkies28.K28Z007.datum729.translatedRoot
    Elkies28.K28Z007.datum727.exponent Elkies28.K28Z007.datum728.exponent Elkies28.K28Z007.datum729.exponent
    Elkies28.K28Z007.datum727.root Elkies28.K28Z007.datum728.root Elkies28.K28Z007.datum729.root
    55144 55145 55146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum727 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum727 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum727 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum728 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum728 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum728 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum729 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum729 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum729 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142829) =
      [(55144, 2), (55145, 2), (55146, 2)])

/-- Fully split scalar CSR row 142830, above 683887. -/
theorem row_142830 : ordinaryPi (FullData.A.row (142830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 683887) := ⟨Elkies28.K28Z007.datum731.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142830 : Fin 149155) 683887
    Elkies28.K28Z007.datum731.translatedRoot Elkies28.K28Z007.datum732.translatedRoot Elkies28.K28Z007.datum733.translatedRoot
    Elkies28.K28Z007.datum731.exponent Elkies28.K28Z007.datum732.exponent Elkies28.K28Z007.datum733.exponent
    Elkies28.K28Z007.datum731.root Elkies28.K28Z007.datum732.root Elkies28.K28Z007.datum733.root
    55148 55149 55150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum731 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum731 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum731 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum732 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum732 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum732 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum733 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum733 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum733 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142830) =
      [(55148, 2), (55149, 2), (55150, 2)])

/-- Fully split scalar CSR row 142831, above 684053. -/
theorem row_142831 : ordinaryPi (FullData.A.row (142831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684053) := ⟨Elkies28.K28Z007.datum743.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142831 : Fin 149155) 684053
    Elkies28.K28Z007.datum743.translatedRoot Elkies28.K28Z007.datum744.translatedRoot Elkies28.K28Z007.datum745.translatedRoot
    Elkies28.K28Z007.datum743.exponent Elkies28.K28Z007.datum744.exponent Elkies28.K28Z007.datum745.exponent
    Elkies28.K28Z007.datum743.root Elkies28.K28Z007.datum744.root Elkies28.K28Z007.datum745.root
    55160 55161 55162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum743 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum743 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum743 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum744 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum744 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum744 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum745 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum745 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum745 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142831) =
      [(55160, 2), (55161, 2), (55162, 2)])

/-- Fully split scalar CSR row 142832, above 684191. -/
theorem row_142832 : ordinaryPi (FullData.A.row (142832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684191) := ⟨Elkies28.K28Z007.datum754.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142832 : Fin 149155) 684191
    Elkies28.K28Z007.datum754.translatedRoot Elkies28.K28Z007.datum755.translatedRoot Elkies28.K28Z007.datum756.translatedRoot
    Elkies28.K28Z007.datum754.exponent Elkies28.K28Z007.datum755.exponent Elkies28.K28Z007.datum756.exponent
    Elkies28.K28Z007.datum754.root Elkies28.K28Z007.datum755.root Elkies28.K28Z007.datum756.root
    55171 55172 55173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum754 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum754 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum754 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum755 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum755 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum755 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum756 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum756 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum756 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142832) =
      [(55171, 2), (55172, 2), (55173, 2)])

/-- Fully split scalar CSR row 142833, above 684217. -/
theorem row_142833 : ordinaryPi (FullData.A.row (142833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684217) := ⟨Elkies28.K28Z007.datum757.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142833 : Fin 149155) 684217
    Elkies28.K28Z007.datum757.translatedRoot Elkies28.K28Z007.datum758.translatedRoot Elkies28.K28Z007.datum759.translatedRoot
    Elkies28.K28Z007.datum757.exponent Elkies28.K28Z007.datum758.exponent Elkies28.K28Z007.datum759.exponent
    Elkies28.K28Z007.datum757.root Elkies28.K28Z007.datum758.root Elkies28.K28Z007.datum759.root
    55174 55175 55176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum757 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum757 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum757 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum758 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum758 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum758 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum759 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum759 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum759 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142833) =
      [(55174, 2), (55175, 2), (55176, 2)])

/-- Fully split scalar CSR row 142834, above 684311. -/
theorem row_142834 : ordinaryPi (FullData.A.row (142834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684311) := ⟨Elkies28.K28Z007.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142834 : Fin 149155) 684311
    Elkies28.K28Z007.datum761.translatedRoot Elkies28.K28Z007.datum762.translatedRoot Elkies28.K28Z007.datum763.translatedRoot
    Elkies28.K28Z007.datum761.exponent Elkies28.K28Z007.datum762.exponent Elkies28.K28Z007.datum763.exponent
    Elkies28.K28Z007.datum761.root Elkies28.K28Z007.datum762.root Elkies28.K28Z007.datum763.root
    55178 55179 55180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum761 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum761 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum761 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum762 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum762 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum762 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum763 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum763 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum763 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142834) =
      [(55178, 2), (55179, 2), (55180, 2)])

/-- Fully split scalar CSR row 142835, above 684451. -/
theorem row_142835 : ordinaryPi (FullData.A.row (142835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684451) := ⟨Elkies28.K28Z007.datum771.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142835 : Fin 149155) 684451
    Elkies28.K28Z007.datum771.translatedRoot Elkies28.K28Z007.datum772.translatedRoot Elkies28.K28Z007.datum773.translatedRoot
    Elkies28.K28Z007.datum771.exponent Elkies28.K28Z007.datum772.exponent Elkies28.K28Z007.datum773.exponent
    Elkies28.K28Z007.datum771.root Elkies28.K28Z007.datum772.root Elkies28.K28Z007.datum773.root
    55188 55189 55190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum771 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum771 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum771 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum772 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum772 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum772 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum773 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum773 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum773 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142835) =
      [(55188, 2), (55189, 2), (55190, 2)])

/-- Fully split scalar CSR row 142836, above 684493. -/
theorem row_142836 : ordinaryPi (FullData.A.row (142836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684493) := ⟨Elkies28.K28Z007.datum776.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142836 : Fin 149155) 684493
    Elkies28.K28Z007.datum776.translatedRoot Elkies28.K28Z007.datum777.translatedRoot Elkies28.K28Z007.datum778.translatedRoot
    Elkies28.K28Z007.datum776.exponent Elkies28.K28Z007.datum777.exponent Elkies28.K28Z007.datum778.exponent
    Elkies28.K28Z007.datum776.root Elkies28.K28Z007.datum777.root Elkies28.K28Z007.datum778.root
    55193 55194 55195
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum776 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum776 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum776 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum777 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum777 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum777 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum778 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum778 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum778 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55195, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142836) =
      [(55193, 2), (55194, 2), (55195, 2)])

/-- Fully split scalar CSR row 142837, above 684527. -/
theorem row_142837 : ordinaryPi (FullData.A.row (142837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684527) := ⟨Elkies28.K28Z007.datum779.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142837 : Fin 149155) 684527
    Elkies28.K28Z007.datum779.translatedRoot Elkies28.K28Z007.datum780.translatedRoot Elkies28.K28Z007.datum781.translatedRoot
    Elkies28.K28Z007.datum779.exponent Elkies28.K28Z007.datum780.exponent Elkies28.K28Z007.datum781.exponent
    Elkies28.K28Z007.datum779.root Elkies28.K28Z007.datum780.root Elkies28.K28Z007.datum781.root
    55196 55197 55198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum779 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum779 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum779 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum780 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum780 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum780 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum781 ∈ Elkies28.K28C275.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum781 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum781 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142837) =
      [(55196, 2), (55197, 2), (55198, 2)])

/-- Fully split scalar CSR row 142838, above 684559. -/
theorem row_142838 : ordinaryPi (FullData.A.row (142838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684559) := ⟨Elkies28.K28Z007.datum783.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142838 : Fin 149155) 684559
    Elkies28.K28Z007.datum783.translatedRoot Elkies28.K28Z007.datum784.translatedRoot Elkies28.K28Z007.datum785.translatedRoot
    Elkies28.K28Z007.datum783.exponent Elkies28.K28Z007.datum784.exponent Elkies28.K28Z007.datum785.exponent
    Elkies28.K28Z007.datum783.root Elkies28.K28Z007.datum784.root Elkies28.K28Z007.datum785.root
    55200 55201 55202
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum783 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum783 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum783 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum784 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum784 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum784 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum785 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum785 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum785 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55202, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142838) =
      [(55200, 2), (55201, 2), (55202, 2)])

/-- Fully split scalar CSR row 142839, above 684767. -/
theorem row_142839 : ordinaryPi (FullData.A.row (142839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684767) := ⟨Elkies28.K28Z007.datum795.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142839 : Fin 149155) 684767
    Elkies28.K28Z007.datum795.translatedRoot Elkies28.K28Z007.datum796.translatedRoot Elkies28.K28Z007.datum797.translatedRoot
    Elkies28.K28Z007.datum795.exponent Elkies28.K28Z007.datum796.exponent Elkies28.K28Z007.datum797.exponent
    Elkies28.K28Z007.datum795.root Elkies28.K28Z007.datum796.root Elkies28.K28Z007.datum797.root
    55212 55213 55214
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum795 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum795 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum795 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum796 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum796 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum796 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum797 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum797 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum797 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55214, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142839) =
      [(55212, 2), (55213, 2), (55214, 2)])

/-- Fully split scalar CSR row 142840, above 684809. -/
theorem row_142840 : ordinaryPi (FullData.A.row (142840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684809) := ⟨Elkies28.K28Z007.datum800.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142840 : Fin 149155) 684809
    Elkies28.K28Z007.datum800.translatedRoot Elkies28.K28Z007.datum801.translatedRoot Elkies28.K28Z007.datum802.translatedRoot
    Elkies28.K28Z007.datum800.exponent Elkies28.K28Z007.datum801.exponent Elkies28.K28Z007.datum802.exponent
    Elkies28.K28Z007.datum800.root Elkies28.K28Z007.datum801.root Elkies28.K28Z007.datum802.root
    55217 55218 55219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum800 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum800 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum800 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum801 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum801 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum801 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum802 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum802 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum802 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142840) =
      [(55217, 2), (55218, 2), (55219, 2)])

/-- Fully split scalar CSR row 142841, above 684923. -/
theorem row_142841 : ordinaryPi (FullData.A.row (142841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684923) := ⟨Elkies28.K28Z007.datum807.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142841 : Fin 149155) 684923
    Elkies28.K28Z007.datum807.translatedRoot Elkies28.K28Z007.datum808.translatedRoot Elkies28.K28Z007.datum809.translatedRoot
    Elkies28.K28Z007.datum807.exponent Elkies28.K28Z007.datum808.exponent Elkies28.K28Z007.datum809.exponent
    Elkies28.K28Z007.datum807.root Elkies28.K28Z007.datum808.root Elkies28.K28Z007.datum809.root
    55224 55225 55226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum807 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum807 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum807 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum808 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum808 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum808 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum809 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum809 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum809 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142841) =
      [(55224, 2), (55225, 2), (55226, 2)])

/-- Fully split scalar CSR row 142842, above 684949. -/
theorem row_142842 : ordinaryPi (FullData.A.row (142842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 684949) := ⟨Elkies28.K28Z007.datum810.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142842 : Fin 149155) 684949
    Elkies28.K28Z007.datum810.translatedRoot Elkies28.K28Z007.datum811.translatedRoot Elkies28.K28Z007.datum812.translatedRoot
    Elkies28.K28Z007.datum810.exponent Elkies28.K28Z007.datum811.exponent Elkies28.K28Z007.datum812.exponent
    Elkies28.K28Z007.datum810.root Elkies28.K28Z007.datum811.root Elkies28.K28Z007.datum812.root
    55227 55228 55229
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum810 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum810 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum810 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum811 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum811 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum811 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum812 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum812 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum812 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55229, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142842) =
      [(55227, 2), (55228, 2), (55229, 2)])

/-- Fully split scalar CSR row 142843, above 685001. -/
theorem row_142843 : ordinaryPi (FullData.A.row (142843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 685001) := ⟨Elkies28.K28Z007.datum815.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142843 : Fin 149155) 685001
    Elkies28.K28Z007.datum815.translatedRoot Elkies28.K28Z007.datum816.translatedRoot Elkies28.K28Z007.datum817.translatedRoot
    Elkies28.K28Z007.datum815.exponent Elkies28.K28Z007.datum816.exponent Elkies28.K28Z007.datum817.exponent
    Elkies28.K28Z007.datum815.root Elkies28.K28Z007.datum816.root Elkies28.K28Z007.datum817.root
    55232 55233 55234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum815 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum815 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum815 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum816 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum816 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum816 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum817 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum817 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum817 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142843) =
      [(55232, 2), (55233, 2), (55234, 2)])

/-- Fully split scalar CSR row 142844, above 685103. -/
theorem row_142844 : ordinaryPi (FullData.A.row (142844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 685103) := ⟨Elkies28.K28Z007.datum823.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142844 : Fin 149155) 685103
    Elkies28.K28Z007.datum823.translatedRoot Elkies28.K28Z007.datum824.translatedRoot Elkies28.K28Z007.datum825.translatedRoot
    Elkies28.K28Z007.datum823.exponent Elkies28.K28Z007.datum824.exponent Elkies28.K28Z007.datum825.exponent
    Elkies28.K28Z007.datum823.root Elkies28.K28Z007.datum824.root Elkies28.K28Z007.datum825.root
    55240 55241 55242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum823 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum823 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum823 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum824 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum824 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum824 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum825 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum825 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum825 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142844) =
      [(55240, 2), (55241, 2), (55242, 2)])

/-- Fully split scalar CSR row 142845, above 685177. -/
theorem row_142845 : ordinaryPi (FullData.A.row (142845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 685177) := ⟨Elkies28.K28Z007.datum827.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142845 : Fin 149155) 685177
    Elkies28.K28Z007.datum827.translatedRoot Elkies28.K28Z007.datum828.translatedRoot Elkies28.K28Z007.datum829.translatedRoot
    Elkies28.K28Z007.datum827.exponent Elkies28.K28Z007.datum828.exponent Elkies28.K28Z007.datum829.exponent
    Elkies28.K28Z007.datum827.root Elkies28.K28Z007.datum828.root Elkies28.K28Z007.datum829.root
    55244 55245 55246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum827 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum827 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum827 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum828 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum828 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum828 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum829 ∈ Elkies28.K28C276.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum829 ∈ Elkies28.K28T00N034.rawData := by
        rw [Elkies28.K28T00N034.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum829 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨55246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142845) =
      [(55244, 2), (55245, 2), (55246, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
