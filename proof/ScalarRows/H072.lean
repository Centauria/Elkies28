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
/-- Fully split scalar CSR row 140846, above 522047. -/
theorem row_140846 : ordinaryPi (FullData.A.row (140846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522047) := ⟨Elkies28.K28Q064.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140846 : Fin 149155) 522047
    Elkies28.K28Q064.datum064.translatedRoot Elkies28.K28Q064.datum065.translatedRoot Elkies28.K28Q064.datum066.translatedRoot
    Elkies28.K28Q064.datum064.exponent Elkies28.K28Q064.datum065.exponent Elkies28.K28Q064.datum066.exponent
    Elkies28.K28Q064.datum064.root Elkies28.K28Q064.datum065.root Elkies28.K28Q064.datum066.root
    43081 43082 43083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum064 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum064 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum065 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum065 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum066 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum066 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140846) =
      [(43081, 2), (43082, 2), (43083, 2)])

/-- Fully split scalar CSR row 140847, above 522061. -/
theorem row_140847 : ordinaryPi (FullData.A.row (140847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522061) := ⟨Elkies28.K28Q064.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140847 : Fin 149155) 522061
    Elkies28.K28Q064.datum067.translatedRoot Elkies28.K28Q064.datum068.translatedRoot Elkies28.K28Q064.datum069.translatedRoot
    Elkies28.K28Q064.datum067.exponent Elkies28.K28Q064.datum068.exponent Elkies28.K28Q064.datum069.exponent
    Elkies28.K28Q064.datum067.root Elkies28.K28Q064.datum068.root Elkies28.K28Q064.datum069.root
    43084 43085 43086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum067 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum067 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum068 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum068 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum069 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum069 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140847) =
      [(43084, 2), (43085, 2), (43086, 2)])

/-- Fully split scalar CSR row 140848, above 522167. -/
theorem row_140848 : ordinaryPi (FullData.A.row (140848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522167) := ⟨Elkies28.K28Q064.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140848 : Fin 149155) 522167
    Elkies28.K28Q064.datum074.translatedRoot Elkies28.K28Q064.datum075.translatedRoot Elkies28.K28Q064.datum076.translatedRoot
    Elkies28.K28Q064.datum074.exponent Elkies28.K28Q064.datum075.exponent Elkies28.K28Q064.datum076.exponent
    Elkies28.K28Q064.datum074.root Elkies28.K28Q064.datum075.root Elkies28.K28Q064.datum076.root
    43091 43092 43093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum074 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum074 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum075 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum075 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum076 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum076 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140848) =
      [(43091, 2), (43092, 2), (43093, 2)])

/-- Fully split scalar CSR row 140849, above 522199. -/
theorem row_140849 : ordinaryPi (FullData.A.row (140849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522199) := ⟨Elkies28.K28Q064.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140849 : Fin 149155) 522199
    Elkies28.K28Q064.datum078.translatedRoot Elkies28.K28Q064.datum079.translatedRoot Elkies28.K28Q064.datum080.translatedRoot
    Elkies28.K28Q064.datum078.exponent Elkies28.K28Q064.datum079.exponent Elkies28.K28Q064.datum080.exponent
    Elkies28.K28Q064.datum078.root Elkies28.K28Q064.datum079.root Elkies28.K28Q064.datum080.root
    43095 43096 43097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum078 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum078 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum079 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum079 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum079 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum080 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum080 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum080 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140849) =
      [(43095, 2), (43096, 2), (43097, 2)])

/-- Fully split scalar CSR row 140850, above 522233. -/
theorem row_140850 : ordinaryPi (FullData.A.row (140850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522233) := ⟨Elkies28.K28Q064.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140850 : Fin 149155) 522233
    Elkies28.K28Q064.datum083.translatedRoot Elkies28.K28Q064.datum084.translatedRoot Elkies28.K28Q064.datum085.translatedRoot
    Elkies28.K28Q064.datum083.exponent Elkies28.K28Q064.datum084.exponent Elkies28.K28Q064.datum085.exponent
    Elkies28.K28Q064.datum083.root Elkies28.K28Q064.datum084.root Elkies28.K28Q064.datum085.root
    43100 43101 43102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum083 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum083 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum084 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum084 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum085 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum085 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140850) =
      [(43100, 2), (43101, 2), (43102, 2)])

/-- Fully split scalar CSR row 140851, above 522289. -/
theorem row_140851 : ordinaryPi (FullData.A.row (140851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522289) := ⟨Elkies28.K28Q064.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140851 : Fin 149155) 522289
    Elkies28.K28Q064.datum089.translatedRoot Elkies28.K28Q064.datum090.translatedRoot Elkies28.K28Q064.datum091.translatedRoot
    Elkies28.K28Q064.datum089.exponent Elkies28.K28Q064.datum090.exponent Elkies28.K28Q064.datum091.exponent
    Elkies28.K28Q064.datum089.root Elkies28.K28Q064.datum090.root Elkies28.K28Q064.datum091.root
    43106 43107 43108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum089 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum089 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum090 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum090 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum090 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum091 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum091 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140851) =
      [(43106, 2), (43107, 2), (43108, 2)])

/-- Fully split scalar CSR row 140852, above 522371. -/
theorem row_140852 : ordinaryPi (FullData.A.row (140852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522371) := ⟨Elkies28.K28Q064.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140852 : Fin 149155) 522371
    Elkies28.K28Q064.datum094.translatedRoot Elkies28.K28Q064.datum095.translatedRoot Elkies28.K28Q064.datum096.translatedRoot
    Elkies28.K28Q064.datum094.exponent Elkies28.K28Q064.datum095.exponent Elkies28.K28Q064.datum096.exponent
    Elkies28.K28Q064.datum094.root Elkies28.K28Q064.datum095.root Elkies28.K28Q064.datum096.root
    43111 43112 43113
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum094 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum094 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum094 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum095 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum095 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum095 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum096 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum096 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43113, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140852) =
      [(43111, 2), (43112, 2), (43113, 2)])

/-- Fully split scalar CSR row 140853, above 522409. -/
theorem row_140853 : ordinaryPi (FullData.A.row (140853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522409) := ⟨Elkies28.K28Q064.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140853 : Fin 149155) 522409
    Elkies28.K28Q064.datum099.translatedRoot Elkies28.K28Q064.datum100.translatedRoot Elkies28.K28Q064.datum101.translatedRoot
    Elkies28.K28Q064.datum099.exponent Elkies28.K28Q064.datum100.exponent Elkies28.K28Q064.datum101.exponent
    Elkies28.K28Q064.datum099.root Elkies28.K28Q064.datum100.root Elkies28.K28Q064.datum101.root
    43116 43117 43118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum099 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum099 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum100 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum100 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum101 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum101 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140853) =
      [(43116, 2), (43117, 2), (43118, 2)])

/-- Fully split scalar CSR row 140854, above 522413. -/
theorem row_140854 : ordinaryPi (FullData.A.row (140854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522413) := ⟨Elkies28.K28Q064.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140854 : Fin 149155) 522413
    Elkies28.K28Q064.datum102.translatedRoot Elkies28.K28Q064.datum103.translatedRoot Elkies28.K28Q064.datum104.translatedRoot
    Elkies28.K28Q064.datum102.exponent Elkies28.K28Q064.datum103.exponent Elkies28.K28Q064.datum104.exponent
    Elkies28.K28Q064.datum102.root Elkies28.K28Q064.datum103.root Elkies28.K28Q064.datum104.root
    43119 43120 43121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum102 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum102 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum102 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum103 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum103 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum104 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum104 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum104 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140854) =
      [(43119, 2), (43120, 2), (43121, 2)])

/-- Fully split scalar CSR row 140855, above 522541. -/
theorem row_140855 : ordinaryPi (FullData.A.row (140855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522541) := ⟨Elkies28.K28Q064.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140855 : Fin 149155) 522541
    Elkies28.K28Q064.datum106.translatedRoot Elkies28.K28Q064.datum107.translatedRoot Elkies28.K28Q064.datum108.translatedRoot
    Elkies28.K28Q064.datum106.exponent Elkies28.K28Q064.datum107.exponent Elkies28.K28Q064.datum108.exponent
    Elkies28.K28Q064.datum106.root Elkies28.K28Q064.datum107.root Elkies28.K28Q064.datum108.root
    43123 43124 43125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum106 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum106 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum107 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum107 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum108 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum108 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140855) =
      [(43123, 2), (43124, 2), (43125, 2)])

/-- Fully split scalar CSR row 140856, above 522623. -/
theorem row_140856 : ordinaryPi (FullData.A.row (140856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522623) := ⟨Elkies28.K28Q064.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140856 : Fin 149155) 522623
    Elkies28.K28Q064.datum110.translatedRoot Elkies28.K28Q064.datum111.translatedRoot Elkies28.K28Q064.datum112.translatedRoot
    Elkies28.K28Q064.datum110.exponent Elkies28.K28Q064.datum111.exponent Elkies28.K28Q064.datum112.exponent
    Elkies28.K28Q064.datum110.root Elkies28.K28Q064.datum111.root Elkies28.K28Q064.datum112.root
    43127 43128 43129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum110 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum110 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum111 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum111 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum111 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum112 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum112 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140856) =
      [(43127, 2), (43128, 2), (43129, 2)])

/-- Fully split scalar CSR row 140857, above 522659. -/
theorem row_140857 : ordinaryPi (FullData.A.row (140857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522659) := ⟨Elkies28.K28Q064.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140857 : Fin 149155) 522659
    Elkies28.K28Q064.datum114.translatedRoot Elkies28.K28Q064.datum115.translatedRoot Elkies28.K28Q064.datum116.translatedRoot
    Elkies28.K28Q064.datum114.exponent Elkies28.K28Q064.datum115.exponent Elkies28.K28Q064.datum116.exponent
    Elkies28.K28Q064.datum114.root Elkies28.K28Q064.datum115.root Elkies28.K28Q064.datum116.root
    43131 43132 43133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum114 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum114 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum115 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum115 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum116 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum116 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140857) =
      [(43131, 2), (43132, 2), (43133, 2)])

/-- Fully split scalar CSR row 140858, above 522707. -/
theorem row_140858 : ordinaryPi (FullData.A.row (140858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522707) := ⟨Elkies28.K28Q064.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140858 : Fin 149155) 522707
    Elkies28.K28Q064.datum119.translatedRoot Elkies28.K28Q064.datum120.translatedRoot Elkies28.K28Q064.datum121.translatedRoot
    Elkies28.K28Q064.datum119.exponent Elkies28.K28Q064.datum120.exponent Elkies28.K28Q064.datum121.exponent
    Elkies28.K28Q064.datum119.root Elkies28.K28Q064.datum120.root Elkies28.K28Q064.datum121.root
    43136 43137 43138
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum119 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum119 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum120 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum120 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum121 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum121 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43138, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140858) =
      [(43136, 2), (43137, 2), (43138, 2)])

/-- Fully split scalar CSR row 140859, above 522787. -/
theorem row_140859 : ordinaryPi (FullData.A.row (140859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522787) := ⟨Elkies28.K28Q064.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140859 : Fin 149155) 522787
    Elkies28.K28Q064.datum126.translatedRoot Elkies28.K28Q064.datum127.translatedRoot Elkies28.K28Q064.datum128.translatedRoot
    Elkies28.K28Q064.datum126.exponent Elkies28.K28Q064.datum127.exponent Elkies28.K28Q064.datum128.exponent
    Elkies28.K28Q064.datum126.root Elkies28.K28Q064.datum127.root Elkies28.K28Q064.datum128.root
    43143 43144 43145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum126 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum126 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum127 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum127 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum128 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum128 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140859) =
      [(43143, 2), (43144, 2), (43145, 2)])

/-- Fully split scalar CSR row 140860, above 522827. -/
theorem row_140860 : ordinaryPi (FullData.A.row (140860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522827) := ⟨Elkies28.K28Q064.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140860 : Fin 149155) 522827
    Elkies28.K28Q064.datum129.translatedRoot Elkies28.K28Q064.datum130.translatedRoot Elkies28.K28Q064.datum131.translatedRoot
    Elkies28.K28Q064.datum129.exponent Elkies28.K28Q064.datum130.exponent Elkies28.K28Q064.datum131.exponent
    Elkies28.K28Q064.datum129.root Elkies28.K28Q064.datum130.root Elkies28.K28Q064.datum131.root
    43146 43147 43148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum129 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum129 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum130 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum130 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum131 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum131 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140860) =
      [(43146, 2), (43147, 2), (43148, 2)])

/-- Fully split scalar CSR row 140861, above 522857. -/
theorem row_140861 : ordinaryPi (FullData.A.row (140861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522857) := ⟨Elkies28.K28Q064.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140861 : Fin 149155) 522857
    Elkies28.K28Q064.datum134.translatedRoot Elkies28.K28Q064.datum135.translatedRoot Elkies28.K28Q064.datum136.translatedRoot
    Elkies28.K28Q064.datum134.exponent Elkies28.K28Q064.datum135.exponent Elkies28.K28Q064.datum136.exponent
    Elkies28.K28Q064.datum134.root Elkies28.K28Q064.datum135.root Elkies28.K28Q064.datum136.root
    43151 43152 43153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum134 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum134 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum135 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum135 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum136 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum136 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140861) =
      [(43151, 2), (43152, 2), (43153, 2)])

/-- Fully split scalar CSR row 140862, above 522871. -/
theorem row_140862 : ordinaryPi (FullData.A.row (140862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522871) := ⟨Elkies28.K28Q064.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140862 : Fin 149155) 522871
    Elkies28.K28Q064.datum137.translatedRoot Elkies28.K28Q064.datum138.translatedRoot Elkies28.K28Q064.datum139.translatedRoot
    Elkies28.K28Q064.datum137.exponent Elkies28.K28Q064.datum138.exponent Elkies28.K28Q064.datum139.exponent
    Elkies28.K28Q064.datum137.root Elkies28.K28Q064.datum138.root Elkies28.K28Q064.datum139.root
    43154 43155 43156
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum137 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum137 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum137 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum138 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum138 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum138 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum139 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum139 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43156, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140862) =
      [(43154, 2), (43155, 2), (43156, 2)])

/-- Fully split scalar CSR row 140863, above 522919. -/
theorem row_140863 : ordinaryPi (FullData.A.row (140863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 522919) := ⟨Elkies28.K28Q064.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140863 : Fin 149155) 522919
    Elkies28.K28Q064.datum142.translatedRoot Elkies28.K28Q064.datum143.translatedRoot Elkies28.K28Q064.datum144.translatedRoot
    Elkies28.K28Q064.datum142.exponent Elkies28.K28Q064.datum143.exponent Elkies28.K28Q064.datum144.exponent
    Elkies28.K28Q064.datum142.root Elkies28.K28Q064.datum143.root Elkies28.K28Q064.datum144.root
    43159 43160 43161
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum142 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum142 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum143 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum143 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum144 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum144 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43161, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140863) =
      [(43159, 2), (43160, 2), (43161, 2)])

/-- Fully split scalar CSR row 140864, above 523007. -/
theorem row_140864 : ordinaryPi (FullData.A.row (140864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 523007) := ⟨Elkies28.K28Q064.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140864 : Fin 149155) 523007
    Elkies28.K28Q064.datum148.translatedRoot Elkies28.K28Q064.datum149.translatedRoot Elkies28.K28Q064.datum150.translatedRoot
    Elkies28.K28Q064.datum148.exponent Elkies28.K28Q064.datum149.exponent Elkies28.K28Q064.datum150.exponent
    Elkies28.K28Q064.datum148.root Elkies28.K28Q064.datum149.root Elkies28.K28Q064.datum150.root
    43165 43166 43167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum148 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum148 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum149 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum149 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum150 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum150 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140864) =
      [(43165, 2), (43166, 2), (43167, 2)])

/-- Fully split scalar CSR row 140865, above 523097. -/
theorem row_140865 : ordinaryPi (FullData.A.row (140865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 523097) := ⟨Elkies28.K28Q064.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140865 : Fin 149155) 523097
    Elkies28.K28Q064.datum153.translatedRoot Elkies28.K28Q064.datum154.translatedRoot Elkies28.K28Q064.datum155.translatedRoot
    Elkies28.K28Q064.datum153.exponent Elkies28.K28Q064.datum154.exponent Elkies28.K28Q064.datum155.exponent
    Elkies28.K28Q064.datum153.root Elkies28.K28Q064.datum154.root Elkies28.K28Q064.datum155.root
    43170 43171 43172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum153 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum153 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum153 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum154 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum154 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum154 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum155 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum155 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140865) =
      [(43170, 2), (43171, 2), (43172, 2)])

/-- Fully split scalar CSR row 140866, above 523297. -/
theorem row_140866 : ordinaryPi (FullData.A.row (140866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 523297) := ⟨Elkies28.K28Q064.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140866 : Fin 149155) 523297
    Elkies28.K28Q064.datum162.translatedRoot Elkies28.K28Q064.datum163.translatedRoot Elkies28.K28Q064.datum164.translatedRoot
    Elkies28.K28Q064.datum162.exponent Elkies28.K28Q064.datum163.exponent Elkies28.K28Q064.datum164.exponent
    Elkies28.K28Q064.datum162.root Elkies28.K28Q064.datum163.root Elkies28.K28Q064.datum164.root
    43179 43180 43181
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum162 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum162 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum163 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum163 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum164 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum164 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum164 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43181, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140866) =
      [(43179, 2), (43180, 2), (43181, 2)])

/-- Fully split scalar CSR row 140867, above 523349. -/
theorem row_140867 : ordinaryPi (FullData.A.row (140867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 523349) := ⟨Elkies28.K28Q064.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140867 : Fin 149155) 523349
    Elkies28.K28Q064.datum165.translatedRoot Elkies28.K28Q064.datum166.translatedRoot Elkies28.K28Q064.datum167.translatedRoot
    Elkies28.K28Q064.datum165.exponent Elkies28.K28Q064.datum166.exponent Elkies28.K28Q064.datum167.exponent
    Elkies28.K28Q064.datum165.root Elkies28.K28Q064.datum166.root Elkies28.K28Q064.datum167.root
    43182 43183 43184
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum165 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum165 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum166 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum166 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum166 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum167 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum167 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum167 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43184, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140867) =
      [(43182, 2), (43183, 2), (43184, 2)])

/-- Fully split scalar CSR row 140868, above 523543. -/
theorem row_140868 : ordinaryPi (FullData.A.row (140868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 523543) := ⟨Elkies28.K28Q064.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140868 : Fin 149155) 523543
    Elkies28.K28Q064.datum179.translatedRoot Elkies28.K28Q064.datum180.translatedRoot Elkies28.K28Q064.datum181.translatedRoot
    Elkies28.K28Q064.datum179.exponent Elkies28.K28Q064.datum180.exponent Elkies28.K28Q064.datum181.exponent
    Elkies28.K28Q064.datum179.root Elkies28.K28Q064.datum180.root Elkies28.K28Q064.datum181.root
    43196 43197 43198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum179 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum179 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum180 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum180 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum181 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum181 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum181 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140868) =
      [(43196, 2), (43197, 2), (43198, 2)])

/-- Fully split scalar CSR row 140869, above 523603. -/
theorem row_140869 : ordinaryPi (FullData.A.row (140869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 523603) := ⟨Elkies28.K28Q064.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140869 : Fin 149155) 523603
    Elkies28.K28Q064.datum186.translatedRoot Elkies28.K28Q064.datum187.translatedRoot Elkies28.K28Q064.datum188.translatedRoot
    Elkies28.K28Q064.datum186.exponent Elkies28.K28Q064.datum187.exponent Elkies28.K28Q064.datum188.exponent
    Elkies28.K28Q064.datum186.root Elkies28.K28Q064.datum187.root Elkies28.K28Q064.datum188.root
    43203 43204 43205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum186 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum186 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum187 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum187 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum188 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum188 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140869) =
      [(43203, 2), (43204, 2), (43205, 2)])

/-- Fully split scalar CSR row 140870, above 523631. -/
theorem row_140870 : ordinaryPi (FullData.A.row (140870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 523631) := ⟨Elkies28.K28Q064.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140870 : Fin 149155) 523631
    Elkies28.K28Q064.datum189.translatedRoot Elkies28.K28Q064.datum190.translatedRoot Elkies28.K28Q064.datum191.translatedRoot
    Elkies28.K28Q064.datum189.exponent Elkies28.K28Q064.datum190.exponent Elkies28.K28Q064.datum191.exponent
    Elkies28.K28Q064.datum189.root Elkies28.K28Q064.datum190.root Elkies28.K28Q064.datum191.root
    43206 43207 43208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum189 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum189 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum190 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum190 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum191 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum191 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140870) =
      [(43206, 2), (43207, 2), (43208, 2)])

/-- Fully split scalar CSR row 140871, above 523667. -/
theorem row_140871 : ordinaryPi (FullData.A.row (140871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 523667) := ⟨Elkies28.K28Q064.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140871 : Fin 149155) 523667
    Elkies28.K28Q064.datum194.translatedRoot Elkies28.K28Q064.datum195.translatedRoot Elkies28.K28Q064.datum196.translatedRoot
    Elkies28.K28Q064.datum194.exponent Elkies28.K28Q064.datum195.exponent Elkies28.K28Q064.datum196.exponent
    Elkies28.K28Q064.datum194.root Elkies28.K28Q064.datum195.root Elkies28.K28Q064.datum196.root
    43211 43212 43213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum194 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum194 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum195 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum195 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum196 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum196 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140871) =
      [(43211, 2), (43212, 2), (43213, 2)])

/-- Fully split scalar CSR row 140872, above 523673. -/
theorem row_140872 : ordinaryPi (FullData.A.row (140872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 523673) := ⟨Elkies28.K28Q064.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140872 : Fin 149155) 523673
    Elkies28.K28Q064.datum198.translatedRoot Elkies28.K28Q064.datum199.translatedRoot Elkies28.K28Q064.datum200.translatedRoot
    Elkies28.K28Q064.datum198.exponent Elkies28.K28Q064.datum199.exponent Elkies28.K28Q064.datum200.exponent
    Elkies28.K28Q064.datum198.root Elkies28.K28Q064.datum199.root Elkies28.K28Q064.datum200.root
    43215 43216 43217
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum198 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum198 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum198 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum199 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum199 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum199 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum200 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum200 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum200 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43217, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140872) =
      [(43215, 2), (43216, 2), (43217, 2)])

/-- Fully split scalar CSR row 140873, above 523793. -/
theorem row_140873 : ordinaryPi (FullData.A.row (140873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 523793) := ⟨Elkies28.K28Q064.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140873 : Fin 149155) 523793
    Elkies28.K28Q064.datum207.translatedRoot Elkies28.K28Q064.datum208.translatedRoot Elkies28.K28Q064.datum209.translatedRoot
    Elkies28.K28Q064.datum207.exponent Elkies28.K28Q064.datum208.exponent Elkies28.K28Q064.datum209.exponent
    Elkies28.K28Q064.datum207.root Elkies28.K28Q064.datum208.root Elkies28.K28Q064.datum209.root
    43224 43225 43226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum207 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum207 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum208 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum208 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum209 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum209 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140873) =
      [(43224, 2), (43225, 2), (43226, 2)])

/-- Fully split scalar CSR row 140874, above 523997. -/
theorem row_140874 : ordinaryPi (FullData.A.row (140874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 523997) := ⟨Elkies28.K28Q064.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140874 : Fin 149155) 523997
    Elkies28.K28Q064.datum218.translatedRoot Elkies28.K28Q064.datum219.translatedRoot Elkies28.K28Q064.datum220.translatedRoot
    Elkies28.K28Q064.datum218.exponent Elkies28.K28Q064.datum219.exponent Elkies28.K28Q064.datum220.exponent
    Elkies28.K28Q064.datum218.root Elkies28.K28Q064.datum219.root Elkies28.K28Q064.datum220.root
    43235 43236 43237
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum218 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum218 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum219 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum219 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum220 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum220 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43237, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140874) =
      [(43235, 2), (43236, 2), (43237, 2)])

/-- Fully split scalar CSR row 140875, above 524197. -/
theorem row_140875 : ordinaryPi (FullData.A.row (140875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524197) := ⟨Elkies28.K28Q064.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140875 : Fin 149155) 524197
    Elkies28.K28Q064.datum232.translatedRoot Elkies28.K28Q064.datum233.translatedRoot Elkies28.K28Q064.datum234.translatedRoot
    Elkies28.K28Q064.datum232.exponent Elkies28.K28Q064.datum233.exponent Elkies28.K28Q064.datum234.exponent
    Elkies28.K28Q064.datum232.root Elkies28.K28Q064.datum233.root Elkies28.K28Q064.datum234.root
    43249 43250 43251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum232 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum232 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum233 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum233 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum233 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum234 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum234 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum234 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140875) =
      [(43249, 2), (43250, 2), (43251, 2)])

/-- Fully split scalar CSR row 140876, above 524231. -/
theorem row_140876 : ordinaryPi (FullData.A.row (140876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524231) := ⟨Elkies28.K28Q064.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140876 : Fin 149155) 524231
    Elkies28.K28Q064.datum237.translatedRoot Elkies28.K28Q064.datum238.translatedRoot Elkies28.K28Q064.datum239.translatedRoot
    Elkies28.K28Q064.datum237.exponent Elkies28.K28Q064.datum238.exponent Elkies28.K28Q064.datum239.exponent
    Elkies28.K28Q064.datum237.root Elkies28.K28Q064.datum238.root Elkies28.K28Q064.datum239.root
    43254 43255 43256
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum237 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum237 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum238 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum238 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum239 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum239 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43256, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140876) =
      [(43254, 2), (43255, 2), (43256, 2)])

/-- Fully split scalar CSR row 140877, above 524257. -/
theorem row_140877 : ordinaryPi (FullData.A.row (140877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524257) := ⟨Elkies28.K28Q064.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140877 : Fin 149155) 524257
    Elkies28.K28Q064.datum241.translatedRoot Elkies28.K28Q064.datum242.translatedRoot Elkies28.K28Q064.datum243.translatedRoot
    Elkies28.K28Q064.datum241.exponent Elkies28.K28Q064.datum242.exponent Elkies28.K28Q064.datum243.exponent
    Elkies28.K28Q064.datum241.root Elkies28.K28Q064.datum242.root Elkies28.K28Q064.datum243.root
    43258 43259 43260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum241 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum241 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum242 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum242 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum243 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum243 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140877) =
      [(43258, 2), (43259, 2), (43260, 2)])

/-- Fully split scalar CSR row 140878, above 524309. -/
theorem row_140878 : ordinaryPi (FullData.A.row (140878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524309) := ⟨Elkies28.K28Q064.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140878 : Fin 149155) 524309
    Elkies28.K28Q064.datum245.translatedRoot Elkies28.K28Q064.datum246.translatedRoot Elkies28.K28Q064.datum247.translatedRoot
    Elkies28.K28Q064.datum245.exponent Elkies28.K28Q064.datum246.exponent Elkies28.K28Q064.datum247.exponent
    Elkies28.K28Q064.datum245.root Elkies28.K28Q064.datum246.root Elkies28.K28Q064.datum247.root
    43262 43263 43264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum245 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum245 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum246 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum246 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum247 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum247 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140878) =
      [(43262, 2), (43263, 2), (43264, 2)])

/-- Fully split scalar CSR row 140879, above 524347. -/
theorem row_140879 : ordinaryPi (FullData.A.row (140879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524347) := ⟨Elkies28.K28Q064.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140879 : Fin 149155) 524347
    Elkies28.K28Q064.datum249.translatedRoot Elkies28.K28Q064.datum250.translatedRoot Elkies28.K28Q064.datum251.translatedRoot
    Elkies28.K28Q064.datum249.exponent Elkies28.K28Q064.datum250.exponent Elkies28.K28Q064.datum251.exponent
    Elkies28.K28Q064.datum249.root Elkies28.K28Q064.datum250.root Elkies28.K28Q064.datum251.root
    43266 43267 43268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum249 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum249 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum250 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum250 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum251 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum251 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum251 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140879) =
      [(43266, 2), (43267, 2), (43268, 2)])

/-- Fully split scalar CSR row 140880, above 524411. -/
theorem row_140880 : ordinaryPi (FullData.A.row (140880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524411) := ⟨Elkies28.K28Q064.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140880 : Fin 149155) 524411
    Elkies28.K28Q064.datum255.translatedRoot Elkies28.K28Q064.datum256.translatedRoot Elkies28.K28Q064.datum257.translatedRoot
    Elkies28.K28Q064.datum255.exponent Elkies28.K28Q064.datum256.exponent Elkies28.K28Q064.datum257.exponent
    Elkies28.K28Q064.datum255.root Elkies28.K28Q064.datum256.root Elkies28.K28Q064.datum257.root
    43272 43273 43274
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum255 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum255 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum256 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum256 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum257 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum257 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43274, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140880) =
      [(43272, 2), (43273, 2), (43274, 2)])

/-- Fully split scalar CSR row 140881, above 524497. -/
theorem row_140881 : ordinaryPi (FullData.A.row (140881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524497) := ⟨Elkies28.K28Q064.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140881 : Fin 149155) 524497
    Elkies28.K28Q064.datum259.translatedRoot Elkies28.K28Q064.datum260.translatedRoot Elkies28.K28Q064.datum261.translatedRoot
    Elkies28.K28Q064.datum259.exponent Elkies28.K28Q064.datum260.exponent Elkies28.K28Q064.datum261.exponent
    Elkies28.K28Q064.datum259.root Elkies28.K28Q064.datum260.root Elkies28.K28Q064.datum261.root
    43276 43277 43278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum259 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum259 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum260 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum260 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum260 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum261 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum261 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140881) =
      [(43276, 2), (43277, 2), (43278, 2)])

/-- Fully split scalar CSR row 140882, above 524803. -/
theorem row_140882 : ordinaryPi (FullData.A.row (140882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524803) := ⟨Elkies28.K28Q064.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140882 : Fin 149155) 524803
    Elkies28.K28Q064.datum271.translatedRoot Elkies28.K28Q064.datum272.translatedRoot Elkies28.K28Q064.datum273.translatedRoot
    Elkies28.K28Q064.datum271.exponent Elkies28.K28Q064.datum272.exponent Elkies28.K28Q064.datum273.exponent
    Elkies28.K28Q064.datum271.root Elkies28.K28Q064.datum272.root Elkies28.K28Q064.datum273.root
    43288 43289 43290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum271 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum271 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum271 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum272 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum272 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum272 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum273 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum273 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140882) =
      [(43288, 2), (43289, 2), (43290, 2)])

/-- Fully split scalar CSR row 140883, above 524863. -/
theorem row_140883 : ordinaryPi (FullData.A.row (140883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524863) := ⟨Elkies28.K28Q064.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140883 : Fin 149155) 524863
    Elkies28.K28Q064.datum276.translatedRoot Elkies28.K28Q064.datum277.translatedRoot Elkies28.K28Q064.datum278.translatedRoot
    Elkies28.K28Q064.datum276.exponent Elkies28.K28Q064.datum277.exponent Elkies28.K28Q064.datum278.exponent
    Elkies28.K28Q064.datum276.root Elkies28.K28Q064.datum277.root Elkies28.K28Q064.datum278.root
    43293 43294 43295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum276 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum276 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum277 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum277 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum277 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum278 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum278 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum278 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140883) =
      [(43293, 2), (43294, 2), (43295, 2)])

/-- Fully split scalar CSR row 140884, above 524893. -/
theorem row_140884 : ordinaryPi (FullData.A.row (140884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524893) := ⟨Elkies28.K28Q064.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140884 : Fin 149155) 524893
    Elkies28.K28Q064.datum281.translatedRoot Elkies28.K28Q064.datum282.translatedRoot Elkies28.K28Q064.datum283.translatedRoot
    Elkies28.K28Q064.datum281.exponent Elkies28.K28Q064.datum282.exponent Elkies28.K28Q064.datum283.exponent
    Elkies28.K28Q064.datum281.root Elkies28.K28Q064.datum282.root Elkies28.K28Q064.datum283.root
    43298 43299 43300
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum281 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum281 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum281 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum282 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum282 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum282 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum283 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum283 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43300, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140884) =
      [(43298, 2), (43299, 2), (43300, 2)])

/-- Fully split scalar CSR row 140885, above 524899. -/
theorem row_140885 : ordinaryPi (FullData.A.row (140885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524899) := ⟨Elkies28.K28Q064.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140885 : Fin 149155) 524899
    Elkies28.K28Q064.datum284.translatedRoot Elkies28.K28Q064.datum285.translatedRoot Elkies28.K28Q064.datum286.translatedRoot
    Elkies28.K28Q064.datum284.exponent Elkies28.K28Q064.datum285.exponent Elkies28.K28Q064.datum286.exponent
    Elkies28.K28Q064.datum284.root Elkies28.K28Q064.datum285.root Elkies28.K28Q064.datum286.root
    43301 43302 43303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum284 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum284 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum285 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum285 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum286 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum286 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140885) =
      [(43301, 2), (43302, 2), (43303, 2)])

/-- Fully split scalar CSR row 140886, above 524921. -/
theorem row_140886 : ordinaryPi (FullData.A.row (140886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524921) := ⟨Elkies28.K28Q064.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140886 : Fin 149155) 524921
    Elkies28.K28Q064.datum287.translatedRoot Elkies28.K28Q064.datum288.translatedRoot Elkies28.K28Q064.datum289.translatedRoot
    Elkies28.K28Q064.datum287.exponent Elkies28.K28Q064.datum288.exponent Elkies28.K28Q064.datum289.exponent
    Elkies28.K28Q064.datum287.root Elkies28.K28Q064.datum288.root Elkies28.K28Q064.datum289.root
    43304 43305 43306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum287 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum287 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum288 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum288 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum289 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum289 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140886) =
      [(43304, 2), (43305, 2), (43306, 2)])

/-- Fully split scalar CSR row 140887, above 524941. -/
theorem row_140887 : ordinaryPi (FullData.A.row (140887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524941) := ⟨Elkies28.K28Q064.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140887 : Fin 149155) 524941
    Elkies28.K28Q064.datum291.translatedRoot Elkies28.K28Q064.datum292.translatedRoot Elkies28.K28Q064.datum293.translatedRoot
    Elkies28.K28Q064.datum291.exponent Elkies28.K28Q064.datum292.exponent Elkies28.K28Q064.datum293.exponent
    Elkies28.K28Q064.datum291.root Elkies28.K28Q064.datum292.root Elkies28.K28Q064.datum293.root
    43308 43309 43310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum291 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum291 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum292 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum292 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum293 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum293 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140887) =
      [(43308, 2), (43309, 2), (43310, 2)])

/-- Fully split scalar CSR row 140888, above 524999. -/
theorem row_140888 : ordinaryPi (FullData.A.row (140888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 524999) := ⟨Elkies28.K28Q064.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140888 : Fin 149155) 524999
    Elkies28.K28Q064.datum299.translatedRoot Elkies28.K28Q064.datum300.translatedRoot Elkies28.K28Q064.datum301.translatedRoot
    Elkies28.K28Q064.datum299.exponent Elkies28.K28Q064.datum300.exponent Elkies28.K28Q064.datum301.exponent
    Elkies28.K28Q064.datum299.root Elkies28.K28Q064.datum300.root Elkies28.K28Q064.datum301.root
    43316 43317 43318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum299 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum299 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum300 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum300 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum301 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum301 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140888) =
      [(43316, 2), (43317, 2), (43318, 2)])

/-- Fully split scalar CSR row 140889, above 525137. -/
theorem row_140889 : ordinaryPi (FullData.A.row (140889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525137) := ⟨Elkies28.K28Q064.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140889 : Fin 149155) 525137
    Elkies28.K28Q064.datum307.translatedRoot Elkies28.K28Q064.datum308.translatedRoot Elkies28.K28Q064.datum309.translatedRoot
    Elkies28.K28Q064.datum307.exponent Elkies28.K28Q064.datum308.exponent Elkies28.K28Q064.datum309.exponent
    Elkies28.K28Q064.datum307.root Elkies28.K28Q064.datum308.root Elkies28.K28Q064.datum309.root
    43324 43325 43326
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum307 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum307 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum308 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum308 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum309 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum309 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43326, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140889) =
      [(43324, 2), (43325, 2), (43326, 2)])

/-- Fully split scalar CSR row 140890, above 525257. -/
theorem row_140890 : ordinaryPi (FullData.A.row (140890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525257) := ⟨Elkies28.K28Q064.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140890 : Fin 149155) 525257
    Elkies28.K28Q064.datum319.translatedRoot Elkies28.K28Q064.datum320.translatedRoot Elkies28.K28Q064.datum321.translatedRoot
    Elkies28.K28Q064.datum319.exponent Elkies28.K28Q064.datum320.exponent Elkies28.K28Q064.datum321.exponent
    Elkies28.K28Q064.datum319.root Elkies28.K28Q064.datum320.root Elkies28.K28Q064.datum321.root
    43336 43337 43338
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum319 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum319 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum320 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum320 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum321 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum321 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43338, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140890) =
      [(43336, 2), (43337, 2), (43338, 2)])

/-- Fully split scalar CSR row 140891, above 525313. -/
theorem row_140891 : ordinaryPi (FullData.A.row (140891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525313) := ⟨Elkies28.K28Q064.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140891 : Fin 149155) 525313
    Elkies28.K28Q064.datum322.translatedRoot Elkies28.K28Q064.datum323.translatedRoot Elkies28.K28Q064.datum324.translatedRoot
    Elkies28.K28Q064.datum322.exponent Elkies28.K28Q064.datum323.exponent Elkies28.K28Q064.datum324.exponent
    Elkies28.K28Q064.datum322.root Elkies28.K28Q064.datum323.root Elkies28.K28Q064.datum324.root
    43339 43340 43341
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum322 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum322 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum323 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum323 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum323 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum324 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum324 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43341, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140891) =
      [(43339, 2), (43340, 2), (43341, 2)])

/-- Fully split scalar CSR row 140892, above 525353. -/
theorem row_140892 : ordinaryPi (FullData.A.row (140892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525353) := ⟨Elkies28.K28Q064.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140892 : Fin 149155) 525353
    Elkies28.K28Q064.datum325.translatedRoot Elkies28.K28Q064.datum326.translatedRoot Elkies28.K28Q064.datum327.translatedRoot
    Elkies28.K28Q064.datum325.exponent Elkies28.K28Q064.datum326.exponent Elkies28.K28Q064.datum327.exponent
    Elkies28.K28Q064.datum325.root Elkies28.K28Q064.datum326.root Elkies28.K28Q064.datum327.root
    43342 43343 43344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum325 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum325 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum326 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum326 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum327 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum327 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum327 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140892) =
      [(43342, 2), (43343, 2), (43344, 2)])

/-- Fully split scalar CSR row 140893, above 525461. -/
theorem row_140893 : ordinaryPi (FullData.A.row (140893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525461) := ⟨Elkies28.K28Q064.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140893 : Fin 149155) 525461
    Elkies28.K28Q064.datum334.translatedRoot Elkies28.K28Q064.datum335.translatedRoot Elkies28.K28Q064.datum336.translatedRoot
    Elkies28.K28Q064.datum334.exponent Elkies28.K28Q064.datum335.exponent Elkies28.K28Q064.datum336.exponent
    Elkies28.K28Q064.datum334.root Elkies28.K28Q064.datum335.root Elkies28.K28Q064.datum336.root
    43351 43352 43353
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum334 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum334 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum334 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum335 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum335 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum335 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum336 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum336 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum336 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43353, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140893) =
      [(43351, 2), (43352, 2), (43353, 2)])

/-- Fully split scalar CSR row 140894, above 525493. -/
theorem row_140894 : ordinaryPi (FullData.A.row (140894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525493) := ⟨Elkies28.K28Q064.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140894 : Fin 149155) 525493
    Elkies28.K28Q064.datum338.translatedRoot Elkies28.K28Q064.datum339.translatedRoot Elkies28.K28Q064.datum340.translatedRoot
    Elkies28.K28Q064.datum338.exponent Elkies28.K28Q064.datum339.exponent Elkies28.K28Q064.datum340.exponent
    Elkies28.K28Q064.datum338.root Elkies28.K28Q064.datum339.root Elkies28.K28Q064.datum340.root
    43355 43356 43357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum338 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum338 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum339 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum339 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum339 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum340 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum340 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140894) =
      [(43355, 2), (43356, 2), (43357, 2)])

/-- Fully split scalar CSR row 140895, above 525541. -/
theorem row_140895 : ordinaryPi (FullData.A.row (140895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525541) := ⟨Elkies28.K28Q064.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140895 : Fin 149155) 525541
    Elkies28.K28Q064.datum342.translatedRoot Elkies28.K28Q064.datum343.translatedRoot Elkies28.K28Q064.datum344.translatedRoot
    Elkies28.K28Q064.datum342.exponent Elkies28.K28Q064.datum343.exponent Elkies28.K28Q064.datum344.exponent
    Elkies28.K28Q064.datum342.root Elkies28.K28Q064.datum343.root Elkies28.K28Q064.datum344.root
    43359 43360 43361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum342 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum342 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum343 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum343 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum344 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum344 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140895) =
      [(43359, 2), (43360, 2), (43361, 2)])

/-- Fully split scalar CSR row 140896, above 525599. -/
theorem row_140896 : ordinaryPi (FullData.A.row (140896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525599) := ⟨Elkies28.K28Q064.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140896 : Fin 149155) 525599
    Elkies28.K28Q064.datum346.translatedRoot Elkies28.K28Q064.datum347.translatedRoot Elkies28.K28Q064.datum348.translatedRoot
    Elkies28.K28Q064.datum346.exponent Elkies28.K28Q064.datum347.exponent Elkies28.K28Q064.datum348.exponent
    Elkies28.K28Q064.datum346.root Elkies28.K28Q064.datum347.root Elkies28.K28Q064.datum348.root
    43363 43364 43365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum346 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum346 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum346 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum347 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum347 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum347 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum348 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum348 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140896) =
      [(43363, 2), (43364, 2), (43365, 2)])

/-- Fully split scalar CSR row 140897, above 525649. -/
theorem row_140897 : ordinaryPi (FullData.A.row (140897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525649) := ⟨Elkies28.K28Q064.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140897 : Fin 149155) 525649
    Elkies28.K28Q064.datum349.translatedRoot Elkies28.K28Q064.datum350.translatedRoot Elkies28.K28Q064.datum351.translatedRoot
    Elkies28.K28Q064.datum349.exponent Elkies28.K28Q064.datum350.exponent Elkies28.K28Q064.datum351.exponent
    Elkies28.K28Q064.datum349.root Elkies28.K28Q064.datum350.root Elkies28.K28Q064.datum351.root
    43366 43367 43368
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum349 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum349 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum350 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum350 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum351 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum351 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum351 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43368, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140897) =
      [(43366, 2), (43367, 2), (43368, 2)])

/-- Fully split scalar CSR row 140898, above 525809. -/
theorem row_140898 : ordinaryPi (FullData.A.row (140898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525809) := ⟨Elkies28.K28Q064.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140898 : Fin 149155) 525809
    Elkies28.K28Q064.datum359.translatedRoot Elkies28.K28Q064.datum360.translatedRoot Elkies28.K28Q064.datum361.translatedRoot
    Elkies28.K28Q064.datum359.exponent Elkies28.K28Q064.datum360.exponent Elkies28.K28Q064.datum361.exponent
    Elkies28.K28Q064.datum359.root Elkies28.K28Q064.datum360.root Elkies28.K28Q064.datum361.root
    43376 43377 43378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum359 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum359 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum359 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum360 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum360 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum360 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum361 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum361 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140898) =
      [(43376, 2), (43377, 2), (43378, 2)])

/-- Fully split scalar CSR row 140899, above 525871. -/
theorem row_140899 : ordinaryPi (FullData.A.row (140899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525871) := ⟨Elkies28.K28Q064.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140899 : Fin 149155) 525871
    Elkies28.K28Q064.datum364.translatedRoot Elkies28.K28Q064.datum365.translatedRoot Elkies28.K28Q064.datum366.translatedRoot
    Elkies28.K28Q064.datum364.exponent Elkies28.K28Q064.datum365.exponent Elkies28.K28Q064.datum366.exponent
    Elkies28.K28Q064.datum364.root Elkies28.K28Q064.datum365.root Elkies28.K28Q064.datum366.root
    43381 43382 43383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum364 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum364 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum365 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum365 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum366 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum366 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140899) =
      [(43381, 2), (43382, 2), (43383, 2)])

/-- Fully split scalar CSR row 140900, above 525913. -/
theorem row_140900 : ordinaryPi (FullData.A.row (140900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525913) := ⟨Elkies28.K28Q064.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140900 : Fin 149155) 525913
    Elkies28.K28Q064.datum369.translatedRoot Elkies28.K28Q064.datum370.translatedRoot Elkies28.K28Q064.datum371.translatedRoot
    Elkies28.K28Q064.datum369.exponent Elkies28.K28Q064.datum370.exponent Elkies28.K28Q064.datum371.exponent
    Elkies28.K28Q064.datum369.root Elkies28.K28Q064.datum370.root Elkies28.K28Q064.datum371.root
    43386 43387 43388
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum369 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum369 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum370 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum370 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum371 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum371 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43388, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140900) =
      [(43386, 2), (43387, 2), (43388, 2)])

/-- Fully split scalar CSR row 140901, above 525961. -/
theorem row_140901 : ordinaryPi (FullData.A.row (140901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 525961) := ⟨Elkies28.K28Q064.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140901 : Fin 149155) 525961
    Elkies28.K28Q064.datum374.translatedRoot Elkies28.K28Q064.datum375.translatedRoot Elkies28.K28Q064.datum376.translatedRoot
    Elkies28.K28Q064.datum374.exponent Elkies28.K28Q064.datum375.exponent Elkies28.K28Q064.datum376.exponent
    Elkies28.K28Q064.datum374.root Elkies28.K28Q064.datum375.root Elkies28.K28Q064.datum376.root
    43391 43392 43393
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum374 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum374 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum374 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum375 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum375 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum376 ∈ Elkies28.K28C216.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum376 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43393, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140901) =
      [(43391, 2), (43392, 2), (43393, 2)])

/-- Fully split scalar CSR row 140902, above 526189. -/
theorem row_140902 : ordinaryPi (FullData.A.row (140902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 526189) := ⟨Elkies28.K28Q064.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140902 : Fin 149155) 526189
    Elkies28.K28Q064.datum383.translatedRoot Elkies28.K28Q064.datum384.translatedRoot Elkies28.K28Q064.datum385.translatedRoot
    Elkies28.K28Q064.datum383.exponent Elkies28.K28Q064.datum384.exponent Elkies28.K28Q064.datum385.exponent
    Elkies28.K28Q064.datum383.root Elkies28.K28Q064.datum384.root Elkies28.K28Q064.datum385.root
    43400 43401 43402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum383 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum383 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum384 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum384 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum385 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum385 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140902) =
      [(43400, 2), (43401, 2), (43402, 2)])

/-- Fully split scalar CSR row 140903, above 526223. -/
theorem row_140903 : ordinaryPi (FullData.A.row (140903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 526223) := ⟨Elkies28.K28Q064.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140903 : Fin 149155) 526223
    Elkies28.K28Q064.datum388.translatedRoot Elkies28.K28Q064.datum389.translatedRoot Elkies28.K28Q064.datum390.translatedRoot
    Elkies28.K28Q064.datum388.exponent Elkies28.K28Q064.datum389.exponent Elkies28.K28Q064.datum390.exponent
    Elkies28.K28Q064.datum388.root Elkies28.K28Q064.datum389.root Elkies28.K28Q064.datum390.root
    43405 43406 43407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum388 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum388 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum388 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum389 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum389 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum390 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum390 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140903) =
      [(43405, 2), (43406, 2), (43407, 2)])

/-- Fully split scalar CSR row 140904, above 526367. -/
theorem row_140904 : ordinaryPi (FullData.A.row (140904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 526367) := ⟨Elkies28.K28Q064.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140904 : Fin 149155) 526367
    Elkies28.K28Q064.datum396.translatedRoot Elkies28.K28Q064.datum397.translatedRoot Elkies28.K28Q064.datum398.translatedRoot
    Elkies28.K28Q064.datum396.exponent Elkies28.K28Q064.datum397.exponent Elkies28.K28Q064.datum398.exponent
    Elkies28.K28Q064.datum396.root Elkies28.K28Q064.datum397.root Elkies28.K28Q064.datum398.root
    43413 43414 43415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum396 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum396 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum396 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum397 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum397 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum398 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum398 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140904) =
      [(43413, 2), (43414, 2), (43415, 2)])

/-- Fully split scalar CSR row 140905, above 526387. -/
theorem row_140905 : ordinaryPi (FullData.A.row (140905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 526387) := ⟨Elkies28.K28Q065.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140905 : Fin 149155) 526387
    Elkies28.K28Q065.datum001.translatedRoot Elkies28.K28Q065.datum002.translatedRoot Elkies28.K28Q065.datum003.translatedRoot
    Elkies28.K28Q065.datum001.exponent Elkies28.K28Q065.datum002.exponent Elkies28.K28Q065.datum003.exponent
    Elkies28.K28Q065.datum001.root Elkies28.K28Q065.datum002.root Elkies28.K28Q065.datum003.root
    43418 43419 43420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum001 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum001 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum001 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum002 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum002 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum003 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum003 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140905) =
      [(43418, 2), (43419, 2), (43420, 2)])

/-- Fully split scalar CSR row 140906, above 526583. -/
theorem row_140906 : ordinaryPi (FullData.A.row (140906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 526583) := ⟨Elkies28.K28Q065.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140906 : Fin 149155) 526583
    Elkies28.K28Q065.datum018.translatedRoot Elkies28.K28Q065.datum019.translatedRoot Elkies28.K28Q065.datum020.translatedRoot
    Elkies28.K28Q065.datum018.exponent Elkies28.K28Q065.datum019.exponent Elkies28.K28Q065.datum020.exponent
    Elkies28.K28Q065.datum018.root Elkies28.K28Q065.datum019.root Elkies28.K28Q065.datum020.root
    43435 43436 43437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum018 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum018 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum019 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum019 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum020 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum020 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140906) =
      [(43435, 2), (43436, 2), (43437, 2)])

/-- Fully split scalar CSR row 140907, above 526637. -/
theorem row_140907 : ordinaryPi (FullData.A.row (140907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 526637) := ⟨Elkies28.K28Q065.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140907 : Fin 149155) 526637
    Elkies28.K28Q065.datum022.translatedRoot Elkies28.K28Q065.datum023.translatedRoot Elkies28.K28Q065.datum024.translatedRoot
    Elkies28.K28Q065.datum022.exponent Elkies28.K28Q065.datum023.exponent Elkies28.K28Q065.datum024.exponent
    Elkies28.K28Q065.datum022.root Elkies28.K28Q065.datum023.root Elkies28.K28Q065.datum024.root
    43439 43440 43441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum022 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum022 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum023 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum023 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum024 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum024 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140907) =
      [(43439, 2), (43440, 2), (43441, 2)])

/-- Fully split scalar CSR row 140908, above 526681. -/
theorem row_140908 : ordinaryPi (FullData.A.row (140908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 526681) := ⟨Elkies28.K28Q065.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140908 : Fin 149155) 526681
    Elkies28.K28Q065.datum028.translatedRoot Elkies28.K28Q065.datum029.translatedRoot Elkies28.K28Q065.datum030.translatedRoot
    Elkies28.K28Q065.datum028.exponent Elkies28.K28Q065.datum029.exponent Elkies28.K28Q065.datum030.exponent
    Elkies28.K28Q065.datum028.root Elkies28.K28Q065.datum029.root Elkies28.K28Q065.datum030.root
    43445 43446 43447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum028 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum028 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum028 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum029 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum029 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum029 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum030 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum030 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140908) =
      [(43445, 2), (43446, 2), (43447, 2)])

/-- Fully split scalar CSR row 140909, above 526709. -/
theorem row_140909 : ordinaryPi (FullData.A.row (140909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 526709) := ⟨Elkies28.K28Q065.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140909 : Fin 149155) 526709
    Elkies28.K28Q065.datum032.translatedRoot Elkies28.K28Q065.datum033.translatedRoot Elkies28.K28Q065.datum034.translatedRoot
    Elkies28.K28Q065.datum032.exponent Elkies28.K28Q065.datum033.exponent Elkies28.K28Q065.datum034.exponent
    Elkies28.K28Q065.datum032.root Elkies28.K28Q065.datum033.root Elkies28.K28Q065.datum034.root
    43449 43450 43451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum032 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum032 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum032 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum033 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum033 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum034 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum034 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140909) =
      [(43449, 2), (43450, 2), (43451, 2)])

/-- Fully split scalar CSR row 140910, above 526733. -/
theorem row_140910 : ordinaryPi (FullData.A.row (140910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 526733) := ⟨Elkies28.K28Q065.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140910 : Fin 149155) 526733
    Elkies28.K28Q065.datum035.translatedRoot Elkies28.K28Q065.datum036.translatedRoot Elkies28.K28Q065.datum037.translatedRoot
    Elkies28.K28Q065.datum035.exponent Elkies28.K28Q065.datum036.exponent Elkies28.K28Q065.datum037.exponent
    Elkies28.K28Q065.datum035.root Elkies28.K28Q065.datum036.root Elkies28.K28Q065.datum037.root
    43452 43453 43454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum035 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum035 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum035 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum036 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum036 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum036 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum037 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum037 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum037 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140910) =
      [(43452, 2), (43453, 2), (43454, 2)])

/-- Fully split scalar CSR row 140911, above 526871. -/
theorem row_140911 : ordinaryPi (FullData.A.row (140911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 526871) := ⟨Elkies28.K28Q065.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140911 : Fin 149155) 526871
    Elkies28.K28Q065.datum046.translatedRoot Elkies28.K28Q065.datum047.translatedRoot Elkies28.K28Q065.datum048.translatedRoot
    Elkies28.K28Q065.datum046.exponent Elkies28.K28Q065.datum047.exponent Elkies28.K28Q065.datum048.exponent
    Elkies28.K28Q065.datum046.root Elkies28.K28Q065.datum047.root Elkies28.K28Q065.datum048.root
    43463 43464 43465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum046 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum046 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum047 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum047 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum048 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum048 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140911) =
      [(43463, 2), (43464, 2), (43465, 2)])

/-- Fully split scalar CSR row 140912, above 527123. -/
theorem row_140912 : ordinaryPi (FullData.A.row (140912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527123) := ⟨Elkies28.K28Q065.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140912 : Fin 149155) 527123
    Elkies28.K28Q065.datum058.translatedRoot Elkies28.K28Q065.datum059.translatedRoot Elkies28.K28Q065.datum060.translatedRoot
    Elkies28.K28Q065.datum058.exponent Elkies28.K28Q065.datum059.exponent Elkies28.K28Q065.datum060.exponent
    Elkies28.K28Q065.datum058.root Elkies28.K28Q065.datum059.root Elkies28.K28Q065.datum060.root
    43475 43476 43477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum058 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum058 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum059 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum059 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum059 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum060 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum060 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140912) =
      [(43475, 2), (43476, 2), (43477, 2)])

/-- Fully split scalar CSR row 140913, above 527129. -/
theorem row_140913 : ordinaryPi (FullData.A.row (140913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527129) := ⟨Elkies28.K28Q065.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140913 : Fin 149155) 527129
    Elkies28.K28Q065.datum061.translatedRoot Elkies28.K28Q065.datum062.translatedRoot Elkies28.K28Q065.datum063.translatedRoot
    Elkies28.K28Q065.datum061.exponent Elkies28.K28Q065.datum062.exponent Elkies28.K28Q065.datum063.exponent
    Elkies28.K28Q065.datum061.root Elkies28.K28Q065.datum062.root Elkies28.K28Q065.datum063.root
    43478 43479 43480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum061 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum061 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum061 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum062 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum062 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum062 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum063 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum063 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140913) =
      [(43478, 2), (43479, 2), (43480, 2)])

/-- Fully split scalar CSR row 140914, above 527237. -/
theorem row_140914 : ordinaryPi (FullData.A.row (140914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527237) := ⟨Elkies28.K28Q065.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140914 : Fin 149155) 527237
    Elkies28.K28Q065.datum067.translatedRoot Elkies28.K28Q065.datum068.translatedRoot Elkies28.K28Q065.datum069.translatedRoot
    Elkies28.K28Q065.datum067.exponent Elkies28.K28Q065.datum068.exponent Elkies28.K28Q065.datum069.exponent
    Elkies28.K28Q065.datum067.root Elkies28.K28Q065.datum068.root Elkies28.K28Q065.datum069.root
    43484 43485 43486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum067 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum067 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum068 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum068 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum069 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum069 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140914) =
      [(43484, 2), (43485, 2), (43486, 2)])

/-- Fully split scalar CSR row 140915, above 527333. -/
theorem row_140915 : ordinaryPi (FullData.A.row (140915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527333) := ⟨Elkies28.K28Q065.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140915 : Fin 149155) 527333
    Elkies28.K28Q065.datum075.translatedRoot Elkies28.K28Q065.datum076.translatedRoot Elkies28.K28Q065.datum077.translatedRoot
    Elkies28.K28Q065.datum075.exponent Elkies28.K28Q065.datum076.exponent Elkies28.K28Q065.datum077.exponent
    Elkies28.K28Q065.datum075.root Elkies28.K28Q065.datum076.root Elkies28.K28Q065.datum077.root
    43492 43493 43494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum075 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum075 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum076 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum076 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum077 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum077 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140915) =
      [(43492, 2), (43493, 2), (43494, 2)])

/-- Fully split scalar CSR row 140916, above 527419. -/
theorem row_140916 : ordinaryPi (FullData.A.row (140916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527419) := ⟨Elkies28.K28Q065.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140916 : Fin 149155) 527419
    Elkies28.K28Q065.datum083.translatedRoot Elkies28.K28Q065.datum084.translatedRoot Elkies28.K28Q065.datum085.translatedRoot
    Elkies28.K28Q065.datum083.exponent Elkies28.K28Q065.datum084.exponent Elkies28.K28Q065.datum085.exponent
    Elkies28.K28Q065.datum083.root Elkies28.K28Q065.datum084.root Elkies28.K28Q065.datum085.root
    43500 43501 43502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum083 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum083 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum084 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum084 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum085 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum085 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140916) =
      [(43500, 2), (43501, 2), (43502, 2)])

/-- Fully split scalar CSR row 140917, above 527489. -/
theorem row_140917 : ordinaryPi (FullData.A.row (140917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527489) := ⟨Elkies28.K28Q065.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140917 : Fin 149155) 527489
    Elkies28.K28Q065.datum088.translatedRoot Elkies28.K28Q065.datum089.translatedRoot Elkies28.K28Q065.datum090.translatedRoot
    Elkies28.K28Q065.datum088.exponent Elkies28.K28Q065.datum089.exponent Elkies28.K28Q065.datum090.exponent
    Elkies28.K28Q065.datum088.root Elkies28.K28Q065.datum089.root Elkies28.K28Q065.datum090.root
    43505 43506 43507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum088 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum088 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum088 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum089 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum089 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum090 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum090 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum090 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140917) =
      [(43505, 2), (43506, 2), (43507, 2)])

/-- Fully split scalar CSR row 140918, above 527563. -/
theorem row_140918 : ordinaryPi (FullData.A.row (140918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527563) := ⟨Elkies28.K28Q065.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140918 : Fin 149155) 527563
    Elkies28.K28Q065.datum091.translatedRoot Elkies28.K28Q065.datum092.translatedRoot Elkies28.K28Q065.datum093.translatedRoot
    Elkies28.K28Q065.datum091.exponent Elkies28.K28Q065.datum092.exponent Elkies28.K28Q065.datum093.exponent
    Elkies28.K28Q065.datum091.root Elkies28.K28Q065.datum092.root Elkies28.K28Q065.datum093.root
    43508 43509 43510
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum091 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum091 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum092 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum092 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum093 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum093 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43510, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140918) =
      [(43508, 2), (43509, 2), (43510, 2)])

/-- Fully split scalar CSR row 140919, above 527581. -/
theorem row_140919 : ordinaryPi (FullData.A.row (140919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527581) := ⟨Elkies28.K28Q065.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140919 : Fin 149155) 527581
    Elkies28.K28Q065.datum094.translatedRoot Elkies28.K28Q065.datum095.translatedRoot Elkies28.K28Q065.datum096.translatedRoot
    Elkies28.K28Q065.datum094.exponent Elkies28.K28Q065.datum095.exponent Elkies28.K28Q065.datum096.exponent
    Elkies28.K28Q065.datum094.root Elkies28.K28Q065.datum095.root Elkies28.K28Q065.datum096.root
    43511 43512 43513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum094 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum094 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum094 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum095 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum095 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum095 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum096 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum096 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140919) =
      [(43511, 2), (43512, 2), (43513, 2)])

/-- Fully split scalar CSR row 140920, above 527591. -/
theorem row_140920 : ordinaryPi (FullData.A.row (140920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527591) := ⟨Elkies28.K28Q065.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140920 : Fin 149155) 527591
    Elkies28.K28Q065.datum097.translatedRoot Elkies28.K28Q065.datum098.translatedRoot Elkies28.K28Q065.datum099.translatedRoot
    Elkies28.K28Q065.datum097.exponent Elkies28.K28Q065.datum098.exponent Elkies28.K28Q065.datum099.exponent
    Elkies28.K28Q065.datum097.root Elkies28.K28Q065.datum098.root Elkies28.K28Q065.datum099.root
    43514 43515 43516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum097 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum097 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum098 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum098 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum099 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum099 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140920) =
      [(43514, 2), (43515, 2), (43516, 2)])

/-- Fully split scalar CSR row 140921, above 527701. -/
theorem row_140921 : ordinaryPi (FullData.A.row (140921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527701) := ⟨Elkies28.K28Q065.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140921 : Fin 149155) 527701
    Elkies28.K28Q065.datum105.translatedRoot Elkies28.K28Q065.datum106.translatedRoot Elkies28.K28Q065.datum107.translatedRoot
    Elkies28.K28Q065.datum105.exponent Elkies28.K28Q065.datum106.exponent Elkies28.K28Q065.datum107.exponent
    Elkies28.K28Q065.datum105.root Elkies28.K28Q065.datum106.root Elkies28.K28Q065.datum107.root
    43522 43523 43524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum105 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum105 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum106 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum106 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum107 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum107 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140921) =
      [(43522, 2), (43523, 2), (43524, 2)])

/-- Fully split scalar CSR row 140922, above 527789. -/
theorem row_140922 : ordinaryPi (FullData.A.row (140922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527789) := ⟨Elkies28.K28Q065.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140922 : Fin 149155) 527789
    Elkies28.K28Q065.datum112.translatedRoot Elkies28.K28Q065.datum113.translatedRoot Elkies28.K28Q065.datum114.translatedRoot
    Elkies28.K28Q065.datum112.exponent Elkies28.K28Q065.datum113.exponent Elkies28.K28Q065.datum114.exponent
    Elkies28.K28Q065.datum112.root Elkies28.K28Q065.datum113.root Elkies28.K28Q065.datum114.root
    43529 43530 43531
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum112 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum112 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum113 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum113 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum113 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum114 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum114 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43531, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140922) =
      [(43529, 2), (43530, 2), (43531, 2)])

/-- Fully split scalar CSR row 140923, above 527909. -/
theorem row_140923 : ordinaryPi (FullData.A.row (140923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527909) := ⟨Elkies28.K28Q065.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140923 : Fin 149155) 527909
    Elkies28.K28Q065.datum117.translatedRoot Elkies28.K28Q065.datum118.translatedRoot Elkies28.K28Q065.datum119.translatedRoot
    Elkies28.K28Q065.datum117.exponent Elkies28.K28Q065.datum118.exponent Elkies28.K28Q065.datum119.exponent
    Elkies28.K28Q065.datum117.root Elkies28.K28Q065.datum118.root Elkies28.K28Q065.datum119.root
    43534 43535 43536
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum117 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum117 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum118 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum118 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum119 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum119 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43536, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140923) =
      [(43534, 2), (43535, 2), (43536, 2)])

/-- Fully split scalar CSR row 140924, above 527929. -/
theorem row_140924 : ordinaryPi (FullData.A.row (140924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527929) := ⟨Elkies28.K28Q065.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140924 : Fin 149155) 527929
    Elkies28.K28Q065.datum120.translatedRoot Elkies28.K28Q065.datum121.translatedRoot Elkies28.K28Q065.datum122.translatedRoot
    Elkies28.K28Q065.datum120.exponent Elkies28.K28Q065.datum121.exponent Elkies28.K28Q065.datum122.exponent
    Elkies28.K28Q065.datum120.root Elkies28.K28Q065.datum121.root Elkies28.K28Q065.datum122.root
    43537 43538 43539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum120 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum120 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum121 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum121 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum122 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum122 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum122 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140924) =
      [(43537, 2), (43538, 2), (43539, 2)])

/-- Fully split scalar CSR row 140925, above 527981. -/
theorem row_140925 : ordinaryPi (FullData.A.row (140925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527981) := ⟨Elkies28.K28Q065.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140925 : Fin 149155) 527981
    Elkies28.K28Q065.datum124.translatedRoot Elkies28.K28Q065.datum125.translatedRoot Elkies28.K28Q065.datum126.translatedRoot
    Elkies28.K28Q065.datum124.exponent Elkies28.K28Q065.datum125.exponent Elkies28.K28Q065.datum126.exponent
    Elkies28.K28Q065.datum124.root Elkies28.K28Q065.datum125.root Elkies28.K28Q065.datum126.root
    43541 43542 43543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum124 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum124 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum124 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum125 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum125 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum126 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum126 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140925) =
      [(43541, 2), (43542, 2), (43543, 2)])

/-- Fully split scalar CSR row 140926, above 527983. -/
theorem row_140926 : ordinaryPi (FullData.A.row (140926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 527983) := ⟨Elkies28.K28Q065.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140926 : Fin 149155) 527983
    Elkies28.K28Q065.datum127.translatedRoot Elkies28.K28Q065.datum128.translatedRoot Elkies28.K28Q065.datum129.translatedRoot
    Elkies28.K28Q065.datum127.exponent Elkies28.K28Q065.datum128.exponent Elkies28.K28Q065.datum129.exponent
    Elkies28.K28Q065.datum127.root Elkies28.K28Q065.datum128.root Elkies28.K28Q065.datum129.root
    43544 43545 43546
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum127 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum127 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum128 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum128 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum129 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum129 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43546, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140926) =
      [(43544, 2), (43545, 2), (43546, 2)])

/-- Fully split scalar CSR row 140927, above 528013. -/
theorem row_140927 : ordinaryPi (FullData.A.row (140927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528013) := ⟨Elkies28.K28Q065.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140927 : Fin 149155) 528013
    Elkies28.K28Q065.datum132.translatedRoot Elkies28.K28Q065.datum133.translatedRoot Elkies28.K28Q065.datum134.translatedRoot
    Elkies28.K28Q065.datum132.exponent Elkies28.K28Q065.datum133.exponent Elkies28.K28Q065.datum134.exponent
    Elkies28.K28Q065.datum132.root Elkies28.K28Q065.datum133.root Elkies28.K28Q065.datum134.root
    43549 43550 43551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum132 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum132 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum133 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum133 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum134 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum134 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140927) =
      [(43549, 2), (43550, 2), (43551, 2)])

/-- Fully split scalar CSR row 140928, above 528043. -/
theorem row_140928 : ordinaryPi (FullData.A.row (140928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528043) := ⟨Elkies28.K28Q065.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140928 : Fin 149155) 528043
    Elkies28.K28Q065.datum136.translatedRoot Elkies28.K28Q065.datum137.translatedRoot Elkies28.K28Q065.datum138.translatedRoot
    Elkies28.K28Q065.datum136.exponent Elkies28.K28Q065.datum137.exponent Elkies28.K28Q065.datum138.exponent
    Elkies28.K28Q065.datum136.root Elkies28.K28Q065.datum137.root Elkies28.K28Q065.datum138.root
    43553 43554 43555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum136 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum136 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum137 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum137 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum137 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum138 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum138 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum138 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140928) =
      [(43553, 2), (43554, 2), (43555, 2)])

/-- Fully split scalar CSR row 140929, above 528131. -/
theorem row_140929 : ordinaryPi (FullData.A.row (140929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528131) := ⟨Elkies28.K28Q065.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140929 : Fin 149155) 528131
    Elkies28.K28Q065.datum141.translatedRoot Elkies28.K28Q065.datum142.translatedRoot Elkies28.K28Q065.datum143.translatedRoot
    Elkies28.K28Q065.datum141.exponent Elkies28.K28Q065.datum142.exponent Elkies28.K28Q065.datum143.exponent
    Elkies28.K28Q065.datum141.root Elkies28.K28Q065.datum142.root Elkies28.K28Q065.datum143.root
    43558 43559 43560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum141 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum141 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum142 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum142 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum143 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum143 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140929) =
      [(43558, 2), (43559, 2), (43560, 2)])

/-- Fully split scalar CSR row 140930, above 528137. -/
theorem row_140930 : ordinaryPi (FullData.A.row (140930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528137) := ⟨Elkies28.K28Q065.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140930 : Fin 149155) 528137
    Elkies28.K28Q065.datum144.translatedRoot Elkies28.K28Q065.datum145.translatedRoot Elkies28.K28Q065.datum146.translatedRoot
    Elkies28.K28Q065.datum144.exponent Elkies28.K28Q065.datum145.exponent Elkies28.K28Q065.datum146.exponent
    Elkies28.K28Q065.datum144.root Elkies28.K28Q065.datum145.root Elkies28.K28Q065.datum146.root
    43561 43562 43563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum144 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum144 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum145 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum145 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum146 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum146 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140930) =
      [(43561, 2), (43562, 2), (43563, 2)])

/-- Fully split scalar CSR row 140931, above 528197. -/
theorem row_140931 : ordinaryPi (FullData.A.row (140931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528197) := ⟨Elkies28.K28Q065.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140931 : Fin 149155) 528197
    Elkies28.K28Q065.datum150.translatedRoot Elkies28.K28Q065.datum151.translatedRoot Elkies28.K28Q065.datum152.translatedRoot
    Elkies28.K28Q065.datum150.exponent Elkies28.K28Q065.datum151.exponent Elkies28.K28Q065.datum152.exponent
    Elkies28.K28Q065.datum150.root Elkies28.K28Q065.datum151.root Elkies28.K28Q065.datum152.root
    43567 43568 43569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum150 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum150 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum151 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum151 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum151 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum152 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum152 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum152 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140931) =
      [(43567, 2), (43568, 2), (43569, 2)])

/-- Fully split scalar CSR row 140932, above 528329. -/
theorem row_140932 : ordinaryPi (FullData.A.row (140932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528329) := ⟨Elkies28.K28Q065.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140932 : Fin 149155) 528329
    Elkies28.K28Q065.datum160.translatedRoot Elkies28.K28Q065.datum161.translatedRoot Elkies28.K28Q065.datum162.translatedRoot
    Elkies28.K28Q065.datum160.exponent Elkies28.K28Q065.datum161.exponent Elkies28.K28Q065.datum162.exponent
    Elkies28.K28Q065.datum160.root Elkies28.K28Q065.datum161.root Elkies28.K28Q065.datum162.root
    43577 43578 43579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum160 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum160 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum161 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum161 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum162 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum162 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140932) =
      [(43577, 2), (43578, 2), (43579, 2)])

/-- Fully split scalar CSR row 140933, above 528401. -/
theorem row_140933 : ordinaryPi (FullData.A.row (140933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528401) := ⟨Elkies28.K28Q065.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140933 : Fin 149155) 528401
    Elkies28.K28Q065.datum165.translatedRoot Elkies28.K28Q065.datum166.translatedRoot Elkies28.K28Q065.datum167.translatedRoot
    Elkies28.K28Q065.datum165.exponent Elkies28.K28Q065.datum166.exponent Elkies28.K28Q065.datum167.exponent
    Elkies28.K28Q065.datum165.root Elkies28.K28Q065.datum166.root Elkies28.K28Q065.datum167.root
    43582 43583 43584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum165 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum165 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum166 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum166 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum166 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum167 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum167 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum167 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140933) =
      [(43582, 2), (43583, 2), (43584, 2)])

/-- Fully split scalar CSR row 140934, above 528419. -/
theorem row_140934 : ordinaryPi (FullData.A.row (140934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528419) := ⟨Elkies28.K28Q065.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140934 : Fin 149155) 528419
    Elkies28.K28Q065.datum168.translatedRoot Elkies28.K28Q065.datum169.translatedRoot Elkies28.K28Q065.datum170.translatedRoot
    Elkies28.K28Q065.datum168.exponent Elkies28.K28Q065.datum169.exponent Elkies28.K28Q065.datum170.exponent
    Elkies28.K28Q065.datum168.root Elkies28.K28Q065.datum169.root Elkies28.K28Q065.datum170.root
    43585 43586 43587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum168 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum168 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum169 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum169 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum170 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum170 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140934) =
      [(43585, 2), (43586, 2), (43587, 2)])

/-- Fully split scalar CSR row 140935, above 528487. -/
theorem row_140935 : ordinaryPi (FullData.A.row (140935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528487) := ⟨Elkies28.K28Q065.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140935 : Fin 149155) 528487
    Elkies28.K28Q065.datum172.translatedRoot Elkies28.K28Q065.datum173.translatedRoot Elkies28.K28Q065.datum174.translatedRoot
    Elkies28.K28Q065.datum172.exponent Elkies28.K28Q065.datum173.exponent Elkies28.K28Q065.datum174.exponent
    Elkies28.K28Q065.datum172.root Elkies28.K28Q065.datum173.root Elkies28.K28Q065.datum174.root
    43589 43590 43591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum172 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum172 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum172 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum173 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum173 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum173 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum174 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum174 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140935) =
      [(43589, 2), (43590, 2), (43591, 2)])

/-- Fully split scalar CSR row 140936, above 528511. -/
theorem row_140936 : ordinaryPi (FullData.A.row (140936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528511) := ⟨Elkies28.K28Q065.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140936 : Fin 149155) 528511
    Elkies28.K28Q065.datum175.translatedRoot Elkies28.K28Q065.datum176.translatedRoot Elkies28.K28Q065.datum177.translatedRoot
    Elkies28.K28Q065.datum175.exponent Elkies28.K28Q065.datum176.exponent Elkies28.K28Q065.datum177.exponent
    Elkies28.K28Q065.datum175.root Elkies28.K28Q065.datum176.root Elkies28.K28Q065.datum177.root
    43592 43593 43594
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum175 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum175 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum176 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum176 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum176 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum177 ∈ Elkies28.K28C217.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum177 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum177 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43594, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140936) =
      [(43592, 2), (43593, 2), (43594, 2)])

/-- Fully split scalar CSR row 140937, above 528799. -/
theorem row_140937 : ordinaryPi (FullData.A.row (140937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528799) := ⟨Elkies28.K28Q065.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140937 : Fin 149155) 528799
    Elkies28.K28Q065.datum194.translatedRoot Elkies28.K28Q065.datum195.translatedRoot Elkies28.K28Q065.datum196.translatedRoot
    Elkies28.K28Q065.datum194.exponent Elkies28.K28Q065.datum195.exponent Elkies28.K28Q065.datum196.exponent
    Elkies28.K28Q065.datum194.root Elkies28.K28Q065.datum195.root Elkies28.K28Q065.datum196.root
    43611 43612 43613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum194 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum194 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum195 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum195 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum196 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum196 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140937) =
      [(43611, 2), (43612, 2), (43613, 2)])

/-- Fully split scalar CSR row 140938, above 528823. -/
theorem row_140938 : ordinaryPi (FullData.A.row (140938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 528823) := ⟨Elkies28.K28Q065.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140938 : Fin 149155) 528823
    Elkies28.K28Q065.datum198.translatedRoot Elkies28.K28Q065.datum199.translatedRoot Elkies28.K28Q065.datum200.translatedRoot
    Elkies28.K28Q065.datum198.exponent Elkies28.K28Q065.datum199.exponent Elkies28.K28Q065.datum200.exponent
    Elkies28.K28Q065.datum198.root Elkies28.K28Q065.datum199.root Elkies28.K28Q065.datum200.root
    43615 43616 43617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum198 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum198 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum198 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum199 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum199 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum199 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum200 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum200 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum200 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140938) =
      [(43615, 2), (43616, 2), (43617, 2)])

/-- Fully split scalar CSR row 140939, above 529003. -/
theorem row_140939 : ordinaryPi (FullData.A.row (140939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 529003) := ⟨Elkies28.K28Q065.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140939 : Fin 149155) 529003
    Elkies28.K28Q065.datum208.translatedRoot Elkies28.K28Q065.datum209.translatedRoot Elkies28.K28Q065.datum210.translatedRoot
    Elkies28.K28Q065.datum208.exponent Elkies28.K28Q065.datum209.exponent Elkies28.K28Q065.datum210.exponent
    Elkies28.K28Q065.datum208.root Elkies28.K28Q065.datum209.root Elkies28.K28Q065.datum210.root
    43625 43626 43627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum208 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum208 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum209 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum209 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum210 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum210 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140939) =
      [(43625, 2), (43626, 2), (43627, 2)])

/-- Fully split scalar CSR row 140940, above 529007. -/
theorem row_140940 : ordinaryPi (FullData.A.row (140940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 529007) := ⟨Elkies28.K28Q065.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140940 : Fin 149155) 529007
    Elkies28.K28Q065.datum211.translatedRoot Elkies28.K28Q065.datum212.translatedRoot Elkies28.K28Q065.datum213.translatedRoot
    Elkies28.K28Q065.datum211.exponent Elkies28.K28Q065.datum212.exponent Elkies28.K28Q065.datum213.exponent
    Elkies28.K28Q065.datum211.root Elkies28.K28Q065.datum212.root Elkies28.K28Q065.datum213.root
    43628 43629 43630
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum211 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum211 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum212 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum212 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum213 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum213 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum213 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43630, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140940) =
      [(43628, 2), (43629, 2), (43630, 2)])

/-- Fully split scalar CSR row 140941, above 529049. -/
theorem row_140941 : ordinaryPi (FullData.A.row (140941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 529049) := ⟨Elkies28.K28Q065.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140941 : Fin 149155) 529049
    Elkies28.K28Q065.datum215.translatedRoot Elkies28.K28Q065.datum216.translatedRoot Elkies28.K28Q065.datum217.translatedRoot
    Elkies28.K28Q065.datum215.exponent Elkies28.K28Q065.datum216.exponent Elkies28.K28Q065.datum217.exponent
    Elkies28.K28Q065.datum215.root Elkies28.K28Q065.datum216.root Elkies28.K28Q065.datum217.root
    43632 43633 43634
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum215 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum215 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum216 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum216 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum217 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum217 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43634, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140941) =
      [(43632, 2), (43633, 2), (43634, 2)])

/-- Fully split scalar CSR row 140942, above 529051. -/
theorem row_140942 : ordinaryPi (FullData.A.row (140942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 529051) := ⟨Elkies28.K28Q065.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140942 : Fin 149155) 529051
    Elkies28.K28Q065.datum218.translatedRoot Elkies28.K28Q065.datum219.translatedRoot Elkies28.K28Q065.datum220.translatedRoot
    Elkies28.K28Q065.datum218.exponent Elkies28.K28Q065.datum219.exponent Elkies28.K28Q065.datum220.exponent
    Elkies28.K28Q065.datum218.root Elkies28.K28Q065.datum219.root Elkies28.K28Q065.datum220.root
    43635 43636 43637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum218 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum218 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum219 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum219 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum220 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum220 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140942) =
      [(43635, 2), (43636, 2), (43637, 2)])

/-- Fully split scalar CSR row 140943, above 529181. -/
theorem row_140943 : ordinaryPi (FullData.A.row (140943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 529181) := ⟨Elkies28.K28Q065.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140943 : Fin 149155) 529181
    Elkies28.K28Q065.datum227.translatedRoot Elkies28.K28Q065.datum228.translatedRoot Elkies28.K28Q065.datum229.translatedRoot
    Elkies28.K28Q065.datum227.exponent Elkies28.K28Q065.datum228.exponent Elkies28.K28Q065.datum229.exponent
    Elkies28.K28Q065.datum227.root Elkies28.K28Q065.datum228.root Elkies28.K28Q065.datum229.root
    43644 43645 43646
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum227 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum227 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum227 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum228 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum228 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum229 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum229 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum229 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43646, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140943) =
      [(43644, 2), (43645, 2), (43646, 2)])

/-- Fully split scalar CSR row 140944, above 529489. -/
theorem row_140944 : ordinaryPi (FullData.A.row (140944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 529489) := ⟨Elkies28.K28Q065.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140944 : Fin 149155) 529489
    Elkies28.K28Q065.datum243.translatedRoot Elkies28.K28Q065.datum244.translatedRoot Elkies28.K28Q065.datum245.translatedRoot
    Elkies28.K28Q065.datum243.exponent Elkies28.K28Q065.datum244.exponent Elkies28.K28Q065.datum245.exponent
    Elkies28.K28Q065.datum243.root Elkies28.K28Q065.datum244.root Elkies28.K28Q065.datum245.root
    43660 43661 43662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum243 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum243 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum244 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum244 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum245 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum245 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140944) =
      [(43660, 2), (43661, 2), (43662, 2)])

/-- Fully split scalar CSR row 140945, above 529517. -/
theorem row_140945 : ordinaryPi (FullData.A.row (140945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 529517) := ⟨Elkies28.K28Q065.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140945 : Fin 149155) 529517
    Elkies28.K28Q065.datum247.translatedRoot Elkies28.K28Q065.datum248.translatedRoot Elkies28.K28Q065.datum249.translatedRoot
    Elkies28.K28Q065.datum247.exponent Elkies28.K28Q065.datum248.exponent Elkies28.K28Q065.datum249.exponent
    Elkies28.K28Q065.datum247.root Elkies28.K28Q065.datum248.root Elkies28.K28Q065.datum249.root
    43664 43665 43666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum247 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum247 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum248 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum248 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum249 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum249 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140945) =
      [(43664, 2), (43665, 2), (43666, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
