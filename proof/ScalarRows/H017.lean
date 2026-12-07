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
/-- Fully split scalar CSR row 135346, above 108421. -/
theorem row_135346 : ordinaryPi (FullData.A.row (135346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108421) := ⟨Elkies28.K28R051.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135346 : Fin 149155) 108421
    Elkies28.K28R051.datum065.translatedRoot Elkies28.K28R051.datum066.translatedRoot Elkies28.K28R051.datum067.translatedRoot
    Elkies28.K28R051.datum065.exponent Elkies28.K28R051.datum066.exponent Elkies28.K28R051.datum067.exponent
    Elkies28.K28R051.datum065.root Elkies28.K28R051.datum066.root Elkies28.K28R051.datum067.root
    10282 10283 10284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum065 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum065 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum066 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum066 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum067 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum067 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135346) =
      [(10282, 2), (10283, 2), (10284, 2)])

/-- Fully split scalar CSR row 135347, above 108457. -/
theorem row_135347 : ordinaryPi (FullData.A.row (135347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108457) := ⟨Elkies28.K28R051.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135347 : Fin 149155) 108457
    Elkies28.K28R051.datum069.translatedRoot Elkies28.K28R051.datum070.translatedRoot Elkies28.K28R051.datum071.translatedRoot
    Elkies28.K28R051.datum069.exponent Elkies28.K28R051.datum070.exponent Elkies28.K28R051.datum071.exponent
    Elkies28.K28R051.datum069.root Elkies28.K28R051.datum070.root Elkies28.K28R051.datum071.root
    10286 10287 10288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum069 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum069 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum070 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum070 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum071 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum071 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135347) =
      [(10286, 2), (10287, 2), (10288, 2)])

/-- Fully split scalar CSR row 135348, above 108517. -/
theorem row_135348 : ordinaryPi (FullData.A.row (135348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108517) := ⟨Elkies28.K28R051.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135348 : Fin 149155) 108517
    Elkies28.K28R051.datum076.translatedRoot Elkies28.K28R051.datum077.translatedRoot Elkies28.K28R051.datum078.translatedRoot
    Elkies28.K28R051.datum076.exponent Elkies28.K28R051.datum077.exponent Elkies28.K28R051.datum078.exponent
    Elkies28.K28R051.datum076.root Elkies28.K28R051.datum077.root Elkies28.K28R051.datum078.root
    10293 10294 10295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum076 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum076 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum077 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum077 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum078 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum078 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135348) =
      [(10293, 2), (10294, 2), (10295, 2)])

/-- Fully split scalar CSR row 135349, above 108631. -/
theorem row_135349 : ordinaryPi (FullData.A.row (135349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108631) := ⟨Elkies28.K28R051.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135349 : Fin 149155) 108631
    Elkies28.K28R051.datum083.translatedRoot Elkies28.K28R051.datum084.translatedRoot Elkies28.K28R051.datum085.translatedRoot
    Elkies28.K28R051.datum083.exponent Elkies28.K28R051.datum084.exponent Elkies28.K28R051.datum085.exponent
    Elkies28.K28R051.datum083.root Elkies28.K28R051.datum084.root Elkies28.K28R051.datum085.root
    10300 10301 10302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum083 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum083 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum084 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum084 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum085 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum085 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135349) =
      [(10300, 2), (10301, 2), (10302, 2)])

/-- Fully split scalar CSR row 135350, above 108643. -/
theorem row_135350 : ordinaryPi (FullData.A.row (135350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108643) := ⟨Elkies28.K28R051.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135350 : Fin 149155) 108643
    Elkies28.K28R051.datum087.translatedRoot Elkies28.K28R051.datum088.translatedRoot Elkies28.K28R051.datum089.translatedRoot
    Elkies28.K28R051.datum087.exponent Elkies28.K28R051.datum088.exponent Elkies28.K28R051.datum089.exponent
    Elkies28.K28R051.datum087.root Elkies28.K28R051.datum088.root Elkies28.K28R051.datum089.root
    10304 10305 10306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum087 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum087 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum088 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum088 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum089 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum089 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135350) =
      [(10304, 2), (10305, 2), (10306, 2)])

/-- Fully split scalar CSR row 135351, above 108761. -/
theorem row_135351 : ordinaryPi (FullData.A.row (135351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108761) := ⟨Elkies28.K28R051.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135351 : Fin 149155) 108761
    Elkies28.K28R051.datum095.translatedRoot Elkies28.K28R051.datum096.translatedRoot Elkies28.K28R051.datum097.translatedRoot
    Elkies28.K28R051.datum095.exponent Elkies28.K28R051.datum096.exponent Elkies28.K28R051.datum097.exponent
    Elkies28.K28R051.datum095.root Elkies28.K28R051.datum096.root Elkies28.K28R051.datum097.root
    10312 10313 10314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum095 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum095 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum096 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum096 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum097 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum097 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135351) =
      [(10312, 2), (10313, 2), (10314, 2)])

/-- Fully split scalar CSR row 135352, above 108821. -/
theorem row_135352 : ordinaryPi (FullData.A.row (135352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108821) := ⟨Elkies28.K28R051.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135352 : Fin 149155) 108821
    Elkies28.K28R051.datum098.translatedRoot Elkies28.K28R051.datum099.translatedRoot Elkies28.K28R051.datum100.translatedRoot
    Elkies28.K28R051.datum098.exponent Elkies28.K28R051.datum099.exponent Elkies28.K28R051.datum100.exponent
    Elkies28.K28R051.datum098.root Elkies28.K28R051.datum099.root Elkies28.K28R051.datum100.root
    10315 10316 10317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum098 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum098 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum099 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum099 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum100 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum100 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135352) =
      [(10315, 2), (10316, 2), (10317, 2)])

/-- Fully split scalar CSR row 135353, above 108893. -/
theorem row_135353 : ordinaryPi (FullData.A.row (135353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108893) := ⟨Elkies28.K28R051.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135353 : Fin 149155) 108893
    Elkies28.K28R051.datum104.translatedRoot Elkies28.K28R051.datum105.translatedRoot Elkies28.K28R051.datum106.translatedRoot
    Elkies28.K28R051.datum104.exponent Elkies28.K28R051.datum105.exponent Elkies28.K28R051.datum106.exponent
    Elkies28.K28R051.datum104.root Elkies28.K28R051.datum105.root Elkies28.K28R051.datum106.root
    10321 10322 10323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum104 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum104 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum105 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum105 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum106 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum106 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135353) =
      [(10321, 2), (10322, 2), (10323, 2)])

/-- Fully split scalar CSR row 135354, above 108959. -/
theorem row_135354 : ordinaryPi (FullData.A.row (135354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108959) := ⟨Elkies28.K28R051.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135354 : Fin 149155) 108959
    Elkies28.K28R051.datum112.translatedRoot Elkies28.K28R051.datum113.translatedRoot Elkies28.K28R051.datum114.translatedRoot
    Elkies28.K28R051.datum112.exponent Elkies28.K28R051.datum113.exponent Elkies28.K28R051.datum114.exponent
    Elkies28.K28R051.datum112.root Elkies28.K28R051.datum113.root Elkies28.K28R051.datum114.root
    10329 10330 10331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum112 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum112 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum113 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum113 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum114 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum114 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135354) =
      [(10329, 2), (10330, 2), (10331, 2)])

/-- Fully split scalar CSR row 135355, above 108961. -/
theorem row_135355 : ordinaryPi (FullData.A.row (135355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 108961) := ⟨Elkies28.K28R051.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135355 : Fin 149155) 108961
    Elkies28.K28R051.datum115.translatedRoot Elkies28.K28R051.datum116.translatedRoot Elkies28.K28R051.datum117.translatedRoot
    Elkies28.K28R051.datum115.exponent Elkies28.K28R051.datum116.exponent Elkies28.K28R051.datum117.exponent
    Elkies28.K28R051.datum115.root Elkies28.K28R051.datum116.root Elkies28.K28R051.datum117.root
    10332 10333 10334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum115 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum115 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum116 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum116 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum117 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum117 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135355) =
      [(10332, 2), (10333, 2), (10334, 2)])

/-- Fully split scalar CSR row 135356, above 109201. -/
theorem row_135356 : ordinaryPi (FullData.A.row (135356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109201) := ⟨Elkies28.K28R051.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135356 : Fin 149155) 109201
    Elkies28.K28R051.datum132.translatedRoot Elkies28.K28R051.datum133.translatedRoot Elkies28.K28R051.datum134.translatedRoot
    Elkies28.K28R051.datum132.exponent Elkies28.K28R051.datum133.exponent Elkies28.K28R051.datum134.exponent
    Elkies28.K28R051.datum132.root Elkies28.K28R051.datum133.root Elkies28.K28R051.datum134.root
    10349 10350 10351
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum132 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum132 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum133 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum133 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum134 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum134 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10351, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135356) =
      [(10349, 2), (10350, 2), (10351, 2)])

/-- Fully split scalar CSR row 135357, above 109253. -/
theorem row_135357 : ordinaryPi (FullData.A.row (135357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109253) := ⟨Elkies28.K28R051.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135357 : Fin 149155) 109253
    Elkies28.K28R051.datum135.translatedRoot Elkies28.K28R051.datum136.translatedRoot Elkies28.K28R051.datum137.translatedRoot
    Elkies28.K28R051.datum135.exponent Elkies28.K28R051.datum136.exponent Elkies28.K28R051.datum137.exponent
    Elkies28.K28R051.datum135.root Elkies28.K28R051.datum136.root Elkies28.K28R051.datum137.root
    10352 10353 10354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum135 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum135 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum136 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum136 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum137 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum137 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135357) =
      [(10352, 2), (10353, 2), (10354, 2)])

/-- Fully split scalar CSR row 135358, above 109297. -/
theorem row_135358 : ordinaryPi (FullData.A.row (135358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109297) := ⟨Elkies28.K28R051.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135358 : Fin 149155) 109297
    Elkies28.K28R051.datum139.translatedRoot Elkies28.K28R051.datum140.translatedRoot Elkies28.K28R051.datum141.translatedRoot
    Elkies28.K28R051.datum139.exponent Elkies28.K28R051.datum140.exponent Elkies28.K28R051.datum141.exponent
    Elkies28.K28R051.datum139.root Elkies28.K28R051.datum140.root Elkies28.K28R051.datum141.root
    10356 10357 10358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum139 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum139 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum140 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum140 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum141 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum141 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135358) =
      [(10356, 2), (10357, 2), (10358, 2)])

/-- Fully split scalar CSR row 135359, above 109313. -/
theorem row_135359 : ordinaryPi (FullData.A.row (135359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109313) := ⟨Elkies28.K28R051.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135359 : Fin 149155) 109313
    Elkies28.K28R051.datum143.translatedRoot Elkies28.K28R051.datum144.translatedRoot Elkies28.K28R051.datum145.translatedRoot
    Elkies28.K28R051.datum143.exponent Elkies28.K28R051.datum144.exponent Elkies28.K28R051.datum145.exponent
    Elkies28.K28R051.datum143.root Elkies28.K28R051.datum144.root Elkies28.K28R051.datum145.root
    10360 10361 10362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum143 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum143 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum144 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum144 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum145 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum145 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135359) =
      [(10360, 2), (10361, 2), (10362, 2)])

/-- Fully split scalar CSR row 135360, above 109471. -/
theorem row_135360 : ordinaryPi (FullData.A.row (135360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109471) := ⟨Elkies28.K28R051.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135360 : Fin 149155) 109471
    Elkies28.K28R051.datum155.translatedRoot Elkies28.K28R051.datum156.translatedRoot Elkies28.K28R051.datum157.translatedRoot
    Elkies28.K28R051.datum155.exponent Elkies28.K28R051.datum156.exponent Elkies28.K28R051.datum157.exponent
    Elkies28.K28R051.datum155.root Elkies28.K28R051.datum156.root Elkies28.K28R051.datum157.root
    10372 10373 10374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum155 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum155 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum156 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum156 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum157 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum157 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135360) =
      [(10372, 2), (10373, 2), (10374, 2)])

/-- Fully split scalar CSR row 135361, above 109621. -/
theorem row_135361 : ordinaryPi (FullData.A.row (135361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109621) := ⟨Elkies28.K28R051.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135361 : Fin 149155) 109621
    Elkies28.K28R051.datum165.translatedRoot Elkies28.K28R051.datum166.translatedRoot Elkies28.K28R051.datum167.translatedRoot
    Elkies28.K28R051.datum165.exponent Elkies28.K28R051.datum166.exponent Elkies28.K28R051.datum167.exponent
    Elkies28.K28R051.datum165.root Elkies28.K28R051.datum166.root Elkies28.K28R051.datum167.root
    10382 10383 10384
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum165 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum165 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum166 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum166 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum167 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum167 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10384, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135361) =
      [(10382, 2), (10383, 2), (10384, 2)])

/-- Fully split scalar CSR row 135362, above 109639. -/
theorem row_135362 : ordinaryPi (FullData.A.row (135362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109639) := ⟨Elkies28.K28R051.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135362 : Fin 149155) 109639
    Elkies28.K28R051.datum168.translatedRoot Elkies28.K28R051.datum169.translatedRoot Elkies28.K28R051.datum170.translatedRoot
    Elkies28.K28R051.datum168.exponent Elkies28.K28R051.datum169.exponent Elkies28.K28R051.datum170.exponent
    Elkies28.K28R051.datum168.root Elkies28.K28R051.datum169.root Elkies28.K28R051.datum170.root
    10385 10386 10387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum168 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum168 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum169 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum169 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum170 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum170 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135362) =
      [(10385, 2), (10386, 2), (10387, 2)])

/-- Fully split scalar CSR row 135363, above 109721. -/
theorem row_135363 : ordinaryPi (FullData.A.row (135363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109721) := ⟨Elkies28.K28R051.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135363 : Fin 149155) 109721
    Elkies28.K28R051.datum175.translatedRoot Elkies28.K28R051.datum176.translatedRoot Elkies28.K28R051.datum177.translatedRoot
    Elkies28.K28R051.datum175.exponent Elkies28.K28R051.datum176.exponent Elkies28.K28R051.datum177.exponent
    Elkies28.K28R051.datum175.root Elkies28.K28R051.datum176.root Elkies28.K28R051.datum177.root
    10392 10393 10394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum175 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum175 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum176 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum176 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum177 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum177 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135363) =
      [(10392, 2), (10393, 2), (10394, 2)])

/-- Fully split scalar CSR row 135364, above 109741. -/
theorem row_135364 : ordinaryPi (FullData.A.row (135364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109741) := ⟨Elkies28.K28R051.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135364 : Fin 149155) 109741
    Elkies28.K28R051.datum178.translatedRoot Elkies28.K28R051.datum179.translatedRoot Elkies28.K28R051.datum180.translatedRoot
    Elkies28.K28R051.datum178.exponent Elkies28.K28R051.datum179.exponent Elkies28.K28R051.datum180.exponent
    Elkies28.K28R051.datum178.root Elkies28.K28R051.datum179.root Elkies28.K28R051.datum180.root
    10395 10396 10397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum178 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum178 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum179 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum179 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum180 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum180 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135364) =
      [(10395, 2), (10396, 2), (10397, 2)])

/-- Fully split scalar CSR row 135365, above 109751. -/
theorem row_135365 : ordinaryPi (FullData.A.row (135365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109751) := ⟨Elkies28.K28R051.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135365 : Fin 149155) 109751
    Elkies28.K28R051.datum181.translatedRoot Elkies28.K28R051.datum182.translatedRoot Elkies28.K28R051.datum183.translatedRoot
    Elkies28.K28R051.datum181.exponent Elkies28.K28R051.datum182.exponent Elkies28.K28R051.datum183.exponent
    Elkies28.K28R051.datum181.root Elkies28.K28R051.datum182.root Elkies28.K28R051.datum183.root
    10398 10399 10400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum181 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum181 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum182 ∈ Elkies28.K28C051.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum182 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum183 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum183 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135365) =
      [(10398, 2), (10399, 2), (10400, 2)])

/-- Fully split scalar CSR row 135366, above 109807. -/
theorem row_135366 : ordinaryPi (FullData.A.row (135366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109807) := ⟨Elkies28.K28R051.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135366 : Fin 149155) 109807
    Elkies28.K28R051.datum185.translatedRoot Elkies28.K28R051.datum186.translatedRoot Elkies28.K28R051.datum187.translatedRoot
    Elkies28.K28R051.datum185.exponent Elkies28.K28R051.datum186.exponent Elkies28.K28R051.datum187.exponent
    Elkies28.K28R051.datum185.root Elkies28.K28R051.datum186.root Elkies28.K28R051.datum187.root
    10402 10403 10404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum185 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum185 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum186 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum186 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum187 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum187 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135366) =
      [(10402, 2), (10403, 2), (10404, 2)])

/-- Fully split scalar CSR row 135367, above 109829. -/
theorem row_135367 : ordinaryPi (FullData.A.row (135367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109829) := ⟨Elkies28.K28R051.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135367 : Fin 149155) 109829
    Elkies28.K28R051.datum188.translatedRoot Elkies28.K28R051.datum189.translatedRoot Elkies28.K28R051.datum190.translatedRoot
    Elkies28.K28R051.datum188.exponent Elkies28.K28R051.datum189.exponent Elkies28.K28R051.datum190.exponent
    Elkies28.K28R051.datum188.root Elkies28.K28R051.datum189.root Elkies28.K28R051.datum190.root
    10405 10406 10407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum188 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum188 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum189 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum189 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum190 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum190 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135367) =
      [(10405, 2), (10406, 2), (10407, 2)])

/-- Fully split scalar CSR row 135368, above 109961. -/
theorem row_135368 : ordinaryPi (FullData.A.row (135368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 109961) := ⟨Elkies28.K28R051.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135368 : Fin 149155) 109961
    Elkies28.K28R051.datum198.translatedRoot Elkies28.K28R051.datum199.translatedRoot Elkies28.K28R052.datum000.translatedRoot
    Elkies28.K28R051.datum198.exponent Elkies28.K28R051.datum199.exponent Elkies28.K28R052.datum000.exponent
    Elkies28.K28R051.datum198.root Elkies28.K28R051.datum199.root Elkies28.K28R052.datum000.root
    10415 10416 10417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum198 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum198 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum199 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum199 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum000 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum000 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135368) =
      [(10415, 2), (10416, 2), (10417, 2)])

/-- Fully split scalar CSR row 135369, above 110017. -/
theorem row_135369 : ordinaryPi (FullData.A.row (135369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110017) := ⟨Elkies28.K28R052.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135369 : Fin 149155) 110017
    Elkies28.K28R052.datum001.translatedRoot Elkies28.K28R052.datum002.translatedRoot Elkies28.K28R052.datum003.translatedRoot
    Elkies28.K28R052.datum001.exponent Elkies28.K28R052.datum002.exponent Elkies28.K28R052.datum003.exponent
    Elkies28.K28R052.datum001.root Elkies28.K28R052.datum002.root Elkies28.K28R052.datum003.root
    10418 10419 10420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum001 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum001 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum002 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum002 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum003 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum003 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135369) =
      [(10418, 2), (10419, 2), (10420, 2)])

/-- Fully split scalar CSR row 135370, above 110083. -/
theorem row_135370 : ordinaryPi (FullData.A.row (135370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110083) := ⟨Elkies28.K28R052.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135370 : Fin 149155) 110083
    Elkies28.K28R052.datum009.translatedRoot Elkies28.K28R052.datum010.translatedRoot Elkies28.K28R052.datum011.translatedRoot
    Elkies28.K28R052.datum009.exponent Elkies28.K28R052.datum010.exponent Elkies28.K28R052.datum011.exponent
    Elkies28.K28R052.datum009.root Elkies28.K28R052.datum010.root Elkies28.K28R052.datum011.root
    10426 10427 10428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum009 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum009 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum010 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum010 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum011 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum011 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135370) =
      [(10426, 2), (10427, 2), (10428, 2)])

/-- Fully split scalar CSR row 135371, above 110221. -/
theorem row_135371 : ordinaryPi (FullData.A.row (135371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110221) := ⟨Elkies28.K28R052.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135371 : Fin 149155) 110221
    Elkies28.K28R052.datum013.translatedRoot Elkies28.K28R052.datum014.translatedRoot Elkies28.K28R052.datum015.translatedRoot
    Elkies28.K28R052.datum013.exponent Elkies28.K28R052.datum014.exponent Elkies28.K28R052.datum015.exponent
    Elkies28.K28R052.datum013.root Elkies28.K28R052.datum014.root Elkies28.K28R052.datum015.root
    10430 10431 10432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum013 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum013 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum014 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum014 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum015 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum015 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135371) =
      [(10430, 2), (10431, 2), (10432, 2)])

/-- Fully split scalar CSR row 135372, above 110359. -/
theorem row_135372 : ordinaryPi (FullData.A.row (135372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110359) := ⟨Elkies28.K28R052.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135372 : Fin 149155) 110359
    Elkies28.K28R052.datum025.translatedRoot Elkies28.K28R052.datum026.translatedRoot Elkies28.K28R052.datum027.translatedRoot
    Elkies28.K28R052.datum025.exponent Elkies28.K28R052.datum026.exponent Elkies28.K28R052.datum027.exponent
    Elkies28.K28R052.datum025.root Elkies28.K28R052.datum026.root Elkies28.K28R052.datum027.root
    10442 10443 10444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum025 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum025 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum026 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum026 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum027 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum027 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135372) =
      [(10442, 2), (10443, 2), (10444, 2)])

/-- Fully split scalar CSR row 135373, above 110437. -/
theorem row_135373 : ordinaryPi (FullData.A.row (135373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110437) := ⟨Elkies28.K28R052.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135373 : Fin 149155) 110437
    Elkies28.K28R052.datum029.translatedRoot Elkies28.K28R052.datum030.translatedRoot Elkies28.K28R052.datum031.translatedRoot
    Elkies28.K28R052.datum029.exponent Elkies28.K28R052.datum030.exponent Elkies28.K28R052.datum031.exponent
    Elkies28.K28R052.datum029.root Elkies28.K28R052.datum030.root Elkies28.K28R052.datum031.root
    10446 10447 10448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum029 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum029 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum030 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum030 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum031 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum031 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135373) =
      [(10446, 2), (10447, 2), (10448, 2)])

/-- Fully split scalar CSR row 135374, above 110503. -/
theorem row_135374 : ordinaryPi (FullData.A.row (135374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110503) := ⟨Elkies28.K28R052.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135374 : Fin 149155) 110503
    Elkies28.K28R052.datum034.translatedRoot Elkies28.K28R052.datum035.translatedRoot Elkies28.K28R052.datum036.translatedRoot
    Elkies28.K28R052.datum034.exponent Elkies28.K28R052.datum035.exponent Elkies28.K28R052.datum036.exponent
    Elkies28.K28R052.datum034.root Elkies28.K28R052.datum035.root Elkies28.K28R052.datum036.root
    10451 10452 10453
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum034 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum034 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum035 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum035 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum036 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum036 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10453, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135374) =
      [(10451, 2), (10452, 2), (10453, 2)])

/-- Fully split scalar CSR row 135375, above 110563. -/
theorem row_135375 : ordinaryPi (FullData.A.row (135375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110563) := ⟨Elkies28.K28R052.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135375 : Fin 149155) 110563
    Elkies28.K28R052.datum040.translatedRoot Elkies28.K28R052.datum041.translatedRoot Elkies28.K28R052.datum042.translatedRoot
    Elkies28.K28R052.datum040.exponent Elkies28.K28R052.datum041.exponent Elkies28.K28R052.datum042.exponent
    Elkies28.K28R052.datum040.root Elkies28.K28R052.datum041.root Elkies28.K28R052.datum042.root
    10457 10458 10459
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum040 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum040 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum041 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum041 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum042 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum042 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10459, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135375) =
      [(10457, 2), (10458, 2), (10459, 2)])

/-- Fully split scalar CSR row 135376, above 110603. -/
theorem row_135376 : ordinaryPi (FullData.A.row (135376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110603) := ⟨Elkies28.K28R052.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135376 : Fin 149155) 110603
    Elkies28.K28R052.datum047.translatedRoot Elkies28.K28R052.datum048.translatedRoot Elkies28.K28R052.datum049.translatedRoot
    Elkies28.K28R052.datum047.exponent Elkies28.K28R052.datum048.exponent Elkies28.K28R052.datum049.exponent
    Elkies28.K28R052.datum047.root Elkies28.K28R052.datum048.root Elkies28.K28R052.datum049.root
    10464 10465 10466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum047 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum047 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum048 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum048 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum049 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum049 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135376) =
      [(10464, 2), (10465, 2), (10466, 2)])

/-- Fully split scalar CSR row 135377, above 110641. -/
theorem row_135377 : ordinaryPi (FullData.A.row (135377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110641) := ⟨Elkies28.K28R052.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135377 : Fin 149155) 110641
    Elkies28.K28R052.datum052.translatedRoot Elkies28.K28R052.datum053.translatedRoot Elkies28.K28R052.datum054.translatedRoot
    Elkies28.K28R052.datum052.exponent Elkies28.K28R052.datum053.exponent Elkies28.K28R052.datum054.exponent
    Elkies28.K28R052.datum052.root Elkies28.K28R052.datum053.root Elkies28.K28R052.datum054.root
    10469 10470 10471
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum052 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum052 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum053 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum053 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum054 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum054 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10471, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135377) =
      [(10469, 2), (10470, 2), (10471, 2)])

/-- Fully split scalar CSR row 135378, above 110647. -/
theorem row_135378 : ordinaryPi (FullData.A.row (135378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110647) := ⟨Elkies28.K28R052.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135378 : Fin 149155) 110647
    Elkies28.K28R052.datum055.translatedRoot Elkies28.K28R052.datum056.translatedRoot Elkies28.K28R052.datum057.translatedRoot
    Elkies28.K28R052.datum055.exponent Elkies28.K28R052.datum056.exponent Elkies28.K28R052.datum057.exponent
    Elkies28.K28R052.datum055.root Elkies28.K28R052.datum056.root Elkies28.K28R052.datum057.root
    10472 10473 10474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum055 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum055 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum056 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum056 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum057 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum057 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135378) =
      [(10472, 2), (10473, 2), (10474, 2)])

/-- Fully split scalar CSR row 135379, above 110681. -/
theorem row_135379 : ordinaryPi (FullData.A.row (135379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110681) := ⟨Elkies28.K28R052.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135379 : Fin 149155) 110681
    Elkies28.K28R052.datum059.translatedRoot Elkies28.K28R052.datum060.translatedRoot Elkies28.K28R052.datum061.translatedRoot
    Elkies28.K28R052.datum059.exponent Elkies28.K28R052.datum060.exponent Elkies28.K28R052.datum061.exponent
    Elkies28.K28R052.datum059.root Elkies28.K28R052.datum060.root Elkies28.K28R052.datum061.root
    10476 10477 10478
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum059 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum059 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum060 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum060 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum061 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum061 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10478, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135379) =
      [(10476, 2), (10477, 2), (10478, 2)])

/-- Fully split scalar CSR row 135380, above 110711. -/
theorem row_135380 : ordinaryPi (FullData.A.row (135380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110711) := ⟨Elkies28.K28R052.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135380 : Fin 149155) 110711
    Elkies28.K28R052.datum062.translatedRoot Elkies28.K28R052.datum063.translatedRoot Elkies28.K28R052.datum064.translatedRoot
    Elkies28.K28R052.datum062.exponent Elkies28.K28R052.datum063.exponent Elkies28.K28R052.datum064.exponent
    Elkies28.K28R052.datum062.root Elkies28.K28R052.datum063.root Elkies28.K28R052.datum064.root
    10479 10480 10481
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum062 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum062 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum063 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum063 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum064 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum064 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10481, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135380) =
      [(10479, 2), (10480, 2), (10481, 2)])

/-- Fully split scalar CSR row 135381, above 110731. -/
theorem row_135381 : ordinaryPi (FullData.A.row (135381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110731) := ⟨Elkies28.K28R052.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135381 : Fin 149155) 110731
    Elkies28.K28R052.datum066.translatedRoot Elkies28.K28R052.datum067.translatedRoot Elkies28.K28R052.datum068.translatedRoot
    Elkies28.K28R052.datum066.exponent Elkies28.K28R052.datum067.exponent Elkies28.K28R052.datum068.exponent
    Elkies28.K28R052.datum066.root Elkies28.K28R052.datum067.root Elkies28.K28R052.datum068.root
    10483 10484 10485
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum066 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum066 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum067 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum067 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum068 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum068 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10485, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135381) =
      [(10483, 2), (10484, 2), (10485, 2)])

/-- Fully split scalar CSR row 135382, above 110879. -/
theorem row_135382 : ordinaryPi (FullData.A.row (135382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 110879) := ⟨Elkies28.K28R052.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135382 : Fin 149155) 110879
    Elkies28.K28R052.datum076.translatedRoot Elkies28.K28R052.datum077.translatedRoot Elkies28.K28R052.datum078.translatedRoot
    Elkies28.K28R052.datum076.exponent Elkies28.K28R052.datum077.exponent Elkies28.K28R052.datum078.exponent
    Elkies28.K28R052.datum076.root Elkies28.K28R052.datum077.root Elkies28.K28R052.datum078.root
    10493 10494 10495
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum076 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum076 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum077 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum077 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum078 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum078 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10495, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135382) =
      [(10493, 2), (10494, 2), (10495, 2)])

/-- Fully split scalar CSR row 135383, above 111029. -/
theorem row_135383 : ordinaryPi (FullData.A.row (135383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111029) := ⟨Elkies28.K28R052.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135383 : Fin 149155) 111029
    Elkies28.K28R052.datum086.translatedRoot Elkies28.K28R052.datum087.translatedRoot Elkies28.K28R052.datum088.translatedRoot
    Elkies28.K28R052.datum086.exponent Elkies28.K28R052.datum087.exponent Elkies28.K28R052.datum088.exponent
    Elkies28.K28R052.datum086.root Elkies28.K28R052.datum087.root Elkies28.K28R052.datum088.root
    10503 10504 10505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum086 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum086 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum087 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum087 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum088 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum088 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135383) =
      [(10503, 2), (10504, 2), (10505, 2)])

/-- Fully split scalar CSR row 135384, above 111049. -/
theorem row_135384 : ordinaryPi (FullData.A.row (135384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111049) := ⟨Elkies28.K28R052.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135384 : Fin 149155) 111049
    Elkies28.K28R052.datum090.translatedRoot Elkies28.K28R052.datum091.translatedRoot Elkies28.K28R052.datum092.translatedRoot
    Elkies28.K28R052.datum090.exponent Elkies28.K28R052.datum091.exponent Elkies28.K28R052.datum092.exponent
    Elkies28.K28R052.datum090.root Elkies28.K28R052.datum091.root Elkies28.K28R052.datum092.root
    10507 10508 10509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum090 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum090 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum091 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum091 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum092 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum092 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135384) =
      [(10507, 2), (10508, 2), (10509, 2)])

/-- Fully split scalar CSR row 135385, above 111109. -/
theorem row_135385 : ordinaryPi (FullData.A.row (135385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111109) := ⟨Elkies28.K28R052.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135385 : Fin 149155) 111109
    Elkies28.K28R052.datum095.translatedRoot Elkies28.K28R052.datum096.translatedRoot Elkies28.K28R052.datum097.translatedRoot
    Elkies28.K28R052.datum095.exponent Elkies28.K28R052.datum096.exponent Elkies28.K28R052.datum097.exponent
    Elkies28.K28R052.datum095.root Elkies28.K28R052.datum096.root Elkies28.K28R052.datum097.root
    10512 10513 10514
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum095 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum095 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum096 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum096 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum097 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum097 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10514, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135385) =
      [(10512, 2), (10513, 2), (10514, 2)])

/-- Fully split scalar CSR row 135386, above 111187. -/
theorem row_135386 : ordinaryPi (FullData.A.row (135386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111187) := ⟨Elkies28.K28R052.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135386 : Fin 149155) 111187
    Elkies28.K28R052.datum101.translatedRoot Elkies28.K28R052.datum102.translatedRoot Elkies28.K28R052.datum103.translatedRoot
    Elkies28.K28R052.datum101.exponent Elkies28.K28R052.datum102.exponent Elkies28.K28R052.datum103.exponent
    Elkies28.K28R052.datum101.root Elkies28.K28R052.datum102.root Elkies28.K28R052.datum103.root
    10518 10519 10520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum101 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum101 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum102 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum102 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum103 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum103 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135386) =
      [(10518, 2), (10519, 2), (10520, 2)])

/-- Fully split scalar CSR row 135387, above 111253. -/
theorem row_135387 : ordinaryPi (FullData.A.row (135387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111253) := ⟨Elkies28.K28R052.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135387 : Fin 149155) 111253
    Elkies28.K28R052.datum106.translatedRoot Elkies28.K28R052.datum107.translatedRoot Elkies28.K28R052.datum108.translatedRoot
    Elkies28.K28R052.datum106.exponent Elkies28.K28R052.datum107.exponent Elkies28.K28R052.datum108.exponent
    Elkies28.K28R052.datum106.root Elkies28.K28R052.datum107.root Elkies28.K28R052.datum108.root
    10523 10524 10525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum106 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum106 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum107 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum107 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum108 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum108 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135387) =
      [(10523, 2), (10524, 2), (10525, 2)])

/-- Fully split scalar CSR row 135388, above 111269. -/
theorem row_135388 : ordinaryPi (FullData.A.row (135388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111269) := ⟨Elkies28.K28R052.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135388 : Fin 149155) 111269
    Elkies28.K28R052.datum110.translatedRoot Elkies28.K28R052.datum111.translatedRoot Elkies28.K28R052.datum112.translatedRoot
    Elkies28.K28R052.datum110.exponent Elkies28.K28R052.datum111.exponent Elkies28.K28R052.datum112.exponent
    Elkies28.K28R052.datum110.root Elkies28.K28R052.datum111.root Elkies28.K28R052.datum112.root
    10527 10528 10529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum110 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum110 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum111 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum111 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum112 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum112 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135388) =
      [(10527, 2), (10528, 2), (10529, 2)])

/-- Fully split scalar CSR row 135389, above 111533. -/
theorem row_135389 : ordinaryPi (FullData.A.row (135389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111533) := ⟨Elkies28.K28R052.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135389 : Fin 149155) 111533
    Elkies28.K28R052.datum123.translatedRoot Elkies28.K28R052.datum124.translatedRoot Elkies28.K28R052.datum125.translatedRoot
    Elkies28.K28R052.datum123.exponent Elkies28.K28R052.datum124.exponent Elkies28.K28R052.datum125.exponent
    Elkies28.K28R052.datum123.root Elkies28.K28R052.datum124.root Elkies28.K28R052.datum125.root
    10540 10541 10542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum123 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum123 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum124 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum124 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum125 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum125 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135389) =
      [(10540, 2), (10541, 2), (10542, 2)])

/-- Fully split scalar CSR row 135390, above 111637. -/
theorem row_135390 : ordinaryPi (FullData.A.row (135390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111637) := ⟨Elkies28.K28R052.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135390 : Fin 149155) 111637
    Elkies28.K28R052.datum132.translatedRoot Elkies28.K28R052.datum133.translatedRoot Elkies28.K28R052.datum134.translatedRoot
    Elkies28.K28R052.datum132.exponent Elkies28.K28R052.datum133.exponent Elkies28.K28R052.datum134.exponent
    Elkies28.K28R052.datum132.root Elkies28.K28R052.datum133.root Elkies28.K28R052.datum134.root
    10549 10550 10551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum132 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum132 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum133 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum133 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum134 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum134 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135390) =
      [(10549, 2), (10550, 2), (10551, 2)])

/-- Fully split scalar CSR row 135391, above 111659. -/
theorem row_135391 : ordinaryPi (FullData.A.row (135391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111659) := ⟨Elkies28.K28R052.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135391 : Fin 149155) 111659
    Elkies28.K28R052.datum136.translatedRoot Elkies28.K28R052.datum137.translatedRoot Elkies28.K28R052.datum138.translatedRoot
    Elkies28.K28R052.datum136.exponent Elkies28.K28R052.datum137.exponent Elkies28.K28R052.datum138.exponent
    Elkies28.K28R052.datum136.root Elkies28.K28R052.datum137.root Elkies28.K28R052.datum138.root
    10553 10554 10555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum136 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum136 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum137 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum137 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum138 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum138 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135391) =
      [(10553, 2), (10554, 2), (10555, 2)])

/-- Fully split scalar CSR row 135392, above 111667. -/
theorem row_135392 : ordinaryPi (FullData.A.row (135392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111667) := ⟨Elkies28.K28R052.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135392 : Fin 149155) 111667
    Elkies28.K28R052.datum139.translatedRoot Elkies28.K28R052.datum140.translatedRoot Elkies28.K28R052.datum141.translatedRoot
    Elkies28.K28R052.datum139.exponent Elkies28.K28R052.datum140.exponent Elkies28.K28R052.datum141.exponent
    Elkies28.K28R052.datum139.root Elkies28.K28R052.datum140.root Elkies28.K28R052.datum141.root
    10556 10557 10558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum139 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum139 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum140 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum140 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum141 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum141 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135392) =
      [(10556, 2), (10557, 2), (10558, 2)])

/-- Fully split scalar CSR row 135393, above 111773. -/
theorem row_135393 : ordinaryPi (FullData.A.row (135393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111773) := ⟨Elkies28.K28R052.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135393 : Fin 149155) 111773
    Elkies28.K28R052.datum147.translatedRoot Elkies28.K28R052.datum148.translatedRoot Elkies28.K28R052.datum149.translatedRoot
    Elkies28.K28R052.datum147.exponent Elkies28.K28R052.datum148.exponent Elkies28.K28R052.datum149.exponent
    Elkies28.K28R052.datum147.root Elkies28.K28R052.datum148.root Elkies28.K28R052.datum149.root
    10564 10565 10566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum147 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum147 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum148 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum148 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum149 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum149 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135393) =
      [(10564, 2), (10565, 2), (10566, 2)])

/-- Fully split scalar CSR row 135394, above 111779. -/
theorem row_135394 : ordinaryPi (FullData.A.row (135394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111779) := ⟨Elkies28.K28R052.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135394 : Fin 149155) 111779
    Elkies28.K28R052.datum150.translatedRoot Elkies28.K28R052.datum151.translatedRoot Elkies28.K28R052.datum152.translatedRoot
    Elkies28.K28R052.datum150.exponent Elkies28.K28R052.datum151.exponent Elkies28.K28R052.datum152.exponent
    Elkies28.K28R052.datum150.root Elkies28.K28R052.datum151.root Elkies28.K28R052.datum152.root
    10567 10568 10569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum150 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum150 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum151 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum151 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum152 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum152 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135394) =
      [(10567, 2), (10568, 2), (10569, 2)])

/-- Fully split scalar CSR row 135395, above 111857. -/
theorem row_135395 : ordinaryPi (FullData.A.row (135395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111857) := ⟨Elkies28.K28R052.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135395 : Fin 149155) 111857
    Elkies28.K28R052.datum158.translatedRoot Elkies28.K28R052.datum159.translatedRoot Elkies28.K28R052.datum160.translatedRoot
    Elkies28.K28R052.datum158.exponent Elkies28.K28R052.datum159.exponent Elkies28.K28R052.datum160.exponent
    Elkies28.K28R052.datum158.root Elkies28.K28R052.datum159.root Elkies28.K28R052.datum160.root
    10575 10576 10577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum158 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum158 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum159 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum159 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum160 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum160 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135395) =
      [(10575, 2), (10576, 2), (10577, 2)])

/-- Fully split scalar CSR row 135396, above 111863. -/
theorem row_135396 : ordinaryPi (FullData.A.row (135396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111863) := ⟨Elkies28.K28R052.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135396 : Fin 149155) 111863
    Elkies28.K28R052.datum161.translatedRoot Elkies28.K28R052.datum162.translatedRoot Elkies28.K28R052.datum163.translatedRoot
    Elkies28.K28R052.datum161.exponent Elkies28.K28R052.datum162.exponent Elkies28.K28R052.datum163.exponent
    Elkies28.K28R052.datum161.root Elkies28.K28R052.datum162.root Elkies28.K28R052.datum163.root
    10578 10579 10580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum161 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum161 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum162 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum162 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum163 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum163 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135396) =
      [(10578, 2), (10579, 2), (10580, 2)])

/-- Fully split scalar CSR row 135397, above 111871. -/
theorem row_135397 : ordinaryPi (FullData.A.row (135397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111871) := ⟨Elkies28.K28R052.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135397 : Fin 149155) 111871
    Elkies28.K28R052.datum164.translatedRoot Elkies28.K28R052.datum165.translatedRoot Elkies28.K28R052.datum166.translatedRoot
    Elkies28.K28R052.datum164.exponent Elkies28.K28R052.datum165.exponent Elkies28.K28R052.datum166.exponent
    Elkies28.K28R052.datum164.root Elkies28.K28R052.datum165.root Elkies28.K28R052.datum166.root
    10581 10582 10583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum164 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum164 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum165 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum165 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum166 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum166 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135397) =
      [(10581, 2), (10582, 2), (10583, 2)])

/-- Fully split scalar CSR row 135398, above 111893. -/
theorem row_135398 : ordinaryPi (FullData.A.row (135398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111893) := ⟨Elkies28.K28R052.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135398 : Fin 149155) 111893
    Elkies28.K28R052.datum167.translatedRoot Elkies28.K28R052.datum168.translatedRoot Elkies28.K28R052.datum169.translatedRoot
    Elkies28.K28R052.datum167.exponent Elkies28.K28R052.datum168.exponent Elkies28.K28R052.datum169.exponent
    Elkies28.K28R052.datum167.root Elkies28.K28R052.datum168.root Elkies28.K28R052.datum169.root
    10584 10585 10586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum167 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum167 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum168 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum168 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum169 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum169 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135398) =
      [(10584, 2), (10585, 2), (10586, 2)])

/-- Fully split scalar CSR row 135399, above 111973. -/
theorem row_135399 : ordinaryPi (FullData.A.row (135399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 111973) := ⟨Elkies28.K28R052.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135399 : Fin 149155) 111973
    Elkies28.K28R052.datum172.translatedRoot Elkies28.K28R052.datum173.translatedRoot Elkies28.K28R052.datum174.translatedRoot
    Elkies28.K28R052.datum172.exponent Elkies28.K28R052.datum173.exponent Elkies28.K28R052.datum174.exponent
    Elkies28.K28R052.datum172.root Elkies28.K28R052.datum173.root Elkies28.K28R052.datum174.root
    10589 10590 10591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum172 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum172 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum173 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum173 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum174 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum174 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135399) =
      [(10589, 2), (10590, 2), (10591, 2)])

/-- Fully split scalar CSR row 135400, above 112019. -/
theorem row_135400 : ordinaryPi (FullData.A.row (135400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 112019) := ⟨Elkies28.K28R052.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135400 : Fin 149155) 112019
    Elkies28.K28R052.datum177.translatedRoot Elkies28.K28R052.datum178.translatedRoot Elkies28.K28R052.datum179.translatedRoot
    Elkies28.K28R052.datum177.exponent Elkies28.K28R052.datum178.exponent Elkies28.K28R052.datum179.exponent
    Elkies28.K28R052.datum177.root Elkies28.K28R052.datum178.root Elkies28.K28R052.datum179.root
    10594 10595 10596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum177 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum177 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum178 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum178 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum179 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum179 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135400) =
      [(10594, 2), (10595, 2), (10596, 2)])

/-- Fully split scalar CSR row 135401, above 112061. -/
theorem row_135401 : ordinaryPi (FullData.A.row (135401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 112061) := ⟨Elkies28.K28R052.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135401 : Fin 149155) 112061
    Elkies28.K28R052.datum181.translatedRoot Elkies28.K28R052.datum182.translatedRoot Elkies28.K28R052.datum183.translatedRoot
    Elkies28.K28R052.datum181.exponent Elkies28.K28R052.datum182.exponent Elkies28.K28R052.datum183.exponent
    Elkies28.K28R052.datum181.root Elkies28.K28R052.datum182.root Elkies28.K28R052.datum183.root
    10598 10599 10600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum181 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum181 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum182 ∈ Elkies28.K28C052.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum182 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum183 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum183 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135401) =
      [(10598, 2), (10599, 2), (10600, 2)])

/-- Fully split scalar CSR row 135402, above 112253. -/
theorem row_135402 : ordinaryPi (FullData.A.row (135402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 112253) := ⟨Elkies28.K28R052.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135402 : Fin 149155) 112253
    Elkies28.K28R052.datum192.translatedRoot Elkies28.K28R052.datum193.translatedRoot Elkies28.K28R052.datum194.translatedRoot
    Elkies28.K28R052.datum192.exponent Elkies28.K28R052.datum193.exponent Elkies28.K28R052.datum194.exponent
    Elkies28.K28R052.datum192.root Elkies28.K28R052.datum193.root Elkies28.K28R052.datum194.root
    10609 10610 10611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum192 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum192 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum193 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum193 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum194 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum194 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135402) =
      [(10609, 2), (10610, 2), (10611, 2)])

/-- Fully split scalar CSR row 135403, above 112261. -/
theorem row_135403 : ordinaryPi (FullData.A.row (135403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 112261) := ⟨Elkies28.K28R052.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135403 : Fin 149155) 112261
    Elkies28.K28R052.datum195.translatedRoot Elkies28.K28R052.datum196.translatedRoot Elkies28.K28R052.datum197.translatedRoot
    Elkies28.K28R052.datum195.exponent Elkies28.K28R052.datum196.exponent Elkies28.K28R052.datum197.exponent
    Elkies28.K28R052.datum195.root Elkies28.K28R052.datum196.root Elkies28.K28R052.datum197.root
    10612 10613 10614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum195 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum195 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum196 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum196 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum197 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum197 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135403) =
      [(10612, 2), (10613, 2), (10614, 2)])

/-- Fully split scalar CSR row 135404, above 112339. -/
theorem row_135404 : ordinaryPi (FullData.A.row (135404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 112339) := ⟨Elkies28.K28R053.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135404 : Fin 149155) 112339
    Elkies28.K28R053.datum005.translatedRoot Elkies28.K28R053.datum006.translatedRoot Elkies28.K28R053.datum007.translatedRoot
    Elkies28.K28R053.datum005.exponent Elkies28.K28R053.datum006.exponent Elkies28.K28R053.datum007.exponent
    Elkies28.K28R053.datum005.root Elkies28.K28R053.datum006.root Elkies28.K28R053.datum007.root
    10622 10623 10624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum005 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum005 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum006 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum006 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum007 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum007 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135404) =
      [(10622, 2), (10623, 2), (10624, 2)])

/-- Fully split scalar CSR row 135405, above 112349. -/
theorem row_135405 : ordinaryPi (FullData.A.row (135405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 112349) := ⟨Elkies28.K28R053.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135405 : Fin 149155) 112349
    Elkies28.K28R053.datum008.translatedRoot Elkies28.K28R053.datum009.translatedRoot Elkies28.K28R053.datum010.translatedRoot
    Elkies28.K28R053.datum008.exponent Elkies28.K28R053.datum009.exponent Elkies28.K28R053.datum010.exponent
    Elkies28.K28R053.datum008.root Elkies28.K28R053.datum009.root Elkies28.K28R053.datum010.root
    10625 10626 10627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum008 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum008 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum009 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum009 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum010 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum010 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135405) =
      [(10625, 2), (10626, 2), (10627, 2)])

/-- Fully split scalar CSR row 135406, above 112543. -/
theorem row_135406 : ordinaryPi (FullData.A.row (135406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 112543) := ⟨Elkies28.K28R053.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135406 : Fin 149155) 112543
    Elkies28.K28R053.datum014.translatedRoot Elkies28.K28R053.datum015.translatedRoot Elkies28.K28R053.datum016.translatedRoot
    Elkies28.K28R053.datum014.exponent Elkies28.K28R053.datum015.exponent Elkies28.K28R053.datum016.exponent
    Elkies28.K28R053.datum014.root Elkies28.K28R053.datum015.root Elkies28.K28R053.datum016.root
    10631 10632 10633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum014 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum014 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum015 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum015 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum016 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum016 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135406) =
      [(10631, 2), (10632, 2), (10633, 2)])

/-- Fully split scalar CSR row 135407, above 112621. -/
theorem row_135407 : ordinaryPi (FullData.A.row (135407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 112621) := ⟨Elkies28.K28R053.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135407 : Fin 149155) 112621
    Elkies28.K28R053.datum022.translatedRoot Elkies28.K28R053.datum023.translatedRoot Elkies28.K28R053.datum024.translatedRoot
    Elkies28.K28R053.datum022.exponent Elkies28.K28R053.datum023.exponent Elkies28.K28R053.datum024.exponent
    Elkies28.K28R053.datum022.root Elkies28.K28R053.datum023.root Elkies28.K28R053.datum024.root
    10639 10640 10641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum022 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum022 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum023 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum023 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum024 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum024 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135407) =
      [(10639, 2), (10640, 2), (10641, 2)])

/-- Fully split scalar CSR row 135408, above 112663. -/
theorem row_135408 : ordinaryPi (FullData.A.row (135408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 112663) := ⟨Elkies28.K28R053.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135408 : Fin 149155) 112663
    Elkies28.K28R053.datum026.translatedRoot Elkies28.K28R053.datum027.translatedRoot Elkies28.K28R053.datum028.translatedRoot
    Elkies28.K28R053.datum026.exponent Elkies28.K28R053.datum027.exponent Elkies28.K28R053.datum028.exponent
    Elkies28.K28R053.datum026.root Elkies28.K28R053.datum027.root Elkies28.K28R053.datum028.root
    10643 10644 10645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum026 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum026 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum027 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum027 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum028 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum028 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135408) =
      [(10643, 2), (10644, 2), (10645, 2)])

/-- Fully split scalar CSR row 135409, above 112757. -/
theorem row_135409 : ordinaryPi (FullData.A.row (135409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 112757) := ⟨Elkies28.K28R053.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135409 : Fin 149155) 112757
    Elkies28.K28R053.datum031.translatedRoot Elkies28.K28R053.datum032.translatedRoot Elkies28.K28R053.datum033.translatedRoot
    Elkies28.K28R053.datum031.exponent Elkies28.K28R053.datum032.exponent Elkies28.K28R053.datum033.exponent
    Elkies28.K28R053.datum031.root Elkies28.K28R053.datum032.root Elkies28.K28R053.datum033.root
    10648 10649 10650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum031 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum031 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum032 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum032 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum033 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum033 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135409) =
      [(10648, 2), (10649, 2), (10650, 2)])

/-- Fully split scalar CSR row 135410, above 113123. -/
theorem row_135410 : ordinaryPi (FullData.A.row (135410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113123) := ⟨Elkies28.K28R053.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135410 : Fin 149155) 113123
    Elkies28.K28R053.datum054.translatedRoot Elkies28.K28R053.datum055.translatedRoot Elkies28.K28R053.datum056.translatedRoot
    Elkies28.K28R053.datum054.exponent Elkies28.K28R053.datum055.exponent Elkies28.K28R053.datum056.exponent
    Elkies28.K28R053.datum054.root Elkies28.K28R053.datum055.root Elkies28.K28R053.datum056.root
    10671 10672 10673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum054 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum054 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum055 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum055 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum056 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum056 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135410) =
      [(10671, 2), (10672, 2), (10673, 2)])

/-- Fully split scalar CSR row 135411, above 113159. -/
theorem row_135411 : ordinaryPi (FullData.A.row (135411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113159) := ⟨Elkies28.K28R053.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135411 : Fin 149155) 113159
    Elkies28.K28R053.datum060.translatedRoot Elkies28.K28R053.datum061.translatedRoot Elkies28.K28R053.datum062.translatedRoot
    Elkies28.K28R053.datum060.exponent Elkies28.K28R053.datum061.exponent Elkies28.K28R053.datum062.exponent
    Elkies28.K28R053.datum060.root Elkies28.K28R053.datum061.root Elkies28.K28R053.datum062.root
    10677 10678 10679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum060 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum060 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum061 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum061 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum062 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum062 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135411) =
      [(10677, 2), (10678, 2), (10679, 2)])

/-- Fully split scalar CSR row 135412, above 113279. -/
theorem row_135412 : ordinaryPi (FullData.A.row (135412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113279) := ⟨Elkies28.K28R053.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135412 : Fin 149155) 113279
    Elkies28.K28R053.datum070.translatedRoot Elkies28.K28R053.datum071.translatedRoot Elkies28.K28R053.datum072.translatedRoot
    Elkies28.K28R053.datum070.exponent Elkies28.K28R053.datum071.exponent Elkies28.K28R053.datum072.exponent
    Elkies28.K28R053.datum070.root Elkies28.K28R053.datum071.root Elkies28.K28R053.datum072.root
    10687 10688 10689
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum070 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum070 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum071 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum071 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum072 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum072 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10689, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135412) =
      [(10687, 2), (10688, 2), (10689, 2)])

/-- Fully split scalar CSR row 135413, above 113363. -/
theorem row_135413 : ordinaryPi (FullData.A.row (135413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113363) := ⟨Elkies28.K28R053.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135413 : Fin 149155) 113363
    Elkies28.K28R053.datum076.translatedRoot Elkies28.K28R053.datum077.translatedRoot Elkies28.K28R053.datum078.translatedRoot
    Elkies28.K28R053.datum076.exponent Elkies28.K28R053.datum077.exponent Elkies28.K28R053.datum078.exponent
    Elkies28.K28R053.datum076.root Elkies28.K28R053.datum077.root Elkies28.K28R053.datum078.root
    10693 10694 10695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum076 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum076 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum077 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum077 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum078 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum078 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135413) =
      [(10693, 2), (10694, 2), (10695, 2)])

/-- Fully split scalar CSR row 135414, above 113567. -/
theorem row_135414 : ordinaryPi (FullData.A.row (135414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113567) := ⟨Elkies28.K28R053.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135414 : Fin 149155) 113567
    Elkies28.K28R053.datum088.translatedRoot Elkies28.K28R053.datum089.translatedRoot Elkies28.K28R053.datum090.translatedRoot
    Elkies28.K28R053.datum088.exponent Elkies28.K28R053.datum089.exponent Elkies28.K28R053.datum090.exponent
    Elkies28.K28R053.datum088.root Elkies28.K28R053.datum089.root Elkies28.K28R053.datum090.root
    10705 10706 10707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum088 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum088 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum089 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum089 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum090 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum090 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135414) =
      [(10705, 2), (10706, 2), (10707, 2)])

/-- Fully split scalar CSR row 135415, above 113683. -/
theorem row_135415 : ordinaryPi (FullData.A.row (135415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113683) := ⟨Elkies28.K28R053.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135415 : Fin 149155) 113683
    Elkies28.K28R053.datum093.translatedRoot Elkies28.K28R053.datum094.translatedRoot Elkies28.K28R053.datum095.translatedRoot
    Elkies28.K28R053.datum093.exponent Elkies28.K28R053.datum094.exponent Elkies28.K28R053.datum095.exponent
    Elkies28.K28R053.datum093.root Elkies28.K28R053.datum094.root Elkies28.K28R053.datum095.root
    10710 10711 10712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum093 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum093 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum094 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum094 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum095 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum095 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135415) =
      [(10710, 2), (10711, 2), (10712, 2)])

/-- Fully split scalar CSR row 135416, above 113717. -/
theorem row_135416 : ordinaryPi (FullData.A.row (135416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113717) := ⟨Elkies28.K28R053.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135416 : Fin 149155) 113717
    Elkies28.K28R053.datum096.translatedRoot Elkies28.K28R053.datum097.translatedRoot Elkies28.K28R053.datum098.translatedRoot
    Elkies28.K28R053.datum096.exponent Elkies28.K28R053.datum097.exponent Elkies28.K28R053.datum098.exponent
    Elkies28.K28R053.datum096.root Elkies28.K28R053.datum097.root Elkies28.K28R053.datum098.root
    10713 10714 10715
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum096 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum096 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum097 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum097 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum098 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum098 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10715, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135416) =
      [(10713, 2), (10714, 2), (10715, 2)])

/-- Fully split scalar CSR row 135417, above 113719. -/
theorem row_135417 : ordinaryPi (FullData.A.row (135417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113719) := ⟨Elkies28.K28R053.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135417 : Fin 149155) 113719
    Elkies28.K28R053.datum099.translatedRoot Elkies28.K28R053.datum100.translatedRoot Elkies28.K28R053.datum101.translatedRoot
    Elkies28.K28R053.datum099.exponent Elkies28.K28R053.datum100.exponent Elkies28.K28R053.datum101.exponent
    Elkies28.K28R053.datum099.root Elkies28.K28R053.datum100.root Elkies28.K28R053.datum101.root
    10716 10717 10718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum099 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum099 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum100 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum100 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum101 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum101 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135417) =
      [(10716, 2), (10717, 2), (10718, 2)])

/-- Fully split scalar CSR row 135418, above 113777. -/
theorem row_135418 : ordinaryPi (FullData.A.row (135418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113777) := ⟨Elkies28.K28R053.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135418 : Fin 149155) 113777
    Elkies28.K28R053.datum106.translatedRoot Elkies28.K28R053.datum107.translatedRoot Elkies28.K28R053.datum108.translatedRoot
    Elkies28.K28R053.datum106.exponent Elkies28.K28R053.datum107.exponent Elkies28.K28R053.datum108.exponent
    Elkies28.K28R053.datum106.root Elkies28.K28R053.datum107.root Elkies28.K28R053.datum108.root
    10723 10724 10725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum106 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum106 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum107 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum107 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum108 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum108 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135418) =
      [(10723, 2), (10724, 2), (10725, 2)])

/-- Fully split scalar CSR row 135419, above 113783. -/
theorem row_135419 : ordinaryPi (FullData.A.row (135419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113783) := ⟨Elkies28.K28R053.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135419 : Fin 149155) 113783
    Elkies28.K28R053.datum110.translatedRoot Elkies28.K28R053.datum111.translatedRoot Elkies28.K28R053.datum112.translatedRoot
    Elkies28.K28R053.datum110.exponent Elkies28.K28R053.datum111.exponent Elkies28.K28R053.datum112.exponent
    Elkies28.K28R053.datum110.root Elkies28.K28R053.datum111.root Elkies28.K28R053.datum112.root
    10727 10728 10729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum110 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum110 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum111 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum111 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum112 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum112 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135419) =
      [(10727, 2), (10728, 2), (10729, 2)])

/-- Fully split scalar CSR row 135420, above 113891. -/
theorem row_135420 : ordinaryPi (FullData.A.row (135420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113891) := ⟨Elkies28.K28R053.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135420 : Fin 149155) 113891
    Elkies28.K28R053.datum118.translatedRoot Elkies28.K28R053.datum119.translatedRoot Elkies28.K28R053.datum120.translatedRoot
    Elkies28.K28R053.datum118.exponent Elkies28.K28R053.datum119.exponent Elkies28.K28R053.datum120.exponent
    Elkies28.K28R053.datum118.root Elkies28.K28R053.datum119.root Elkies28.K28R053.datum120.root
    10735 10736 10737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum118 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum118 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum119 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum119 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum120 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum120 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135420) =
      [(10735, 2), (10736, 2), (10737, 2)])

/-- Fully split scalar CSR row 135421, above 113903. -/
theorem row_135421 : ordinaryPi (FullData.A.row (135421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113903) := ⟨Elkies28.K28R053.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135421 : Fin 149155) 113903
    Elkies28.K28R053.datum122.translatedRoot Elkies28.K28R053.datum123.translatedRoot Elkies28.K28R053.datum124.translatedRoot
    Elkies28.K28R053.datum122.exponent Elkies28.K28R053.datum123.exponent Elkies28.K28R053.datum124.exponent
    Elkies28.K28R053.datum122.root Elkies28.K28R053.datum123.root Elkies28.K28R053.datum124.root
    10739 10740 10741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum122 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum122 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum123 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum123 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum124 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum124 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135421) =
      [(10739, 2), (10740, 2), (10741, 2)])

/-- Fully split scalar CSR row 135422, above 113957. -/
theorem row_135422 : ordinaryPi (FullData.A.row (135422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 113957) := ⟨Elkies28.K28R053.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135422 : Fin 149155) 113957
    Elkies28.K28R053.datum126.translatedRoot Elkies28.K28R053.datum127.translatedRoot Elkies28.K28R053.datum128.translatedRoot
    Elkies28.K28R053.datum126.exponent Elkies28.K28R053.datum127.exponent Elkies28.K28R053.datum128.exponent
    Elkies28.K28R053.datum126.root Elkies28.K28R053.datum127.root Elkies28.K28R053.datum128.root
    10743 10744 10745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum126 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum126 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum127 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum127 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum128 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum128 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135422) =
      [(10743, 2), (10744, 2), (10745, 2)])

/-- Fully split scalar CSR row 135423, above 114077. -/
theorem row_135423 : ordinaryPi (FullData.A.row (135423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114077) := ⟨Elkies28.K28R053.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135423 : Fin 149155) 114077
    Elkies28.K28R053.datum136.translatedRoot Elkies28.K28R053.datum137.translatedRoot Elkies28.K28R053.datum138.translatedRoot
    Elkies28.K28R053.datum136.exponent Elkies28.K28R053.datum137.exponent Elkies28.K28R053.datum138.exponent
    Elkies28.K28R053.datum136.root Elkies28.K28R053.datum137.root Elkies28.K28R053.datum138.root
    10753 10754 10755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum136 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum136 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum137 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum137 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum138 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum138 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135423) =
      [(10753, 2), (10754, 2), (10755, 2)])

/-- Fully split scalar CSR row 135424, above 114089. -/
theorem row_135424 : ordinaryPi (FullData.A.row (135424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114089) := ⟨Elkies28.K28R053.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135424 : Fin 149155) 114089
    Elkies28.K28R053.datum140.translatedRoot Elkies28.K28R053.datum141.translatedRoot Elkies28.K28R053.datum142.translatedRoot
    Elkies28.K28R053.datum140.exponent Elkies28.K28R053.datum141.exponent Elkies28.K28R053.datum142.exponent
    Elkies28.K28R053.datum140.root Elkies28.K28R053.datum141.root Elkies28.K28R053.datum142.root
    10757 10758 10759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum140 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum140 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum141 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum141 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum142 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum142 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135424) =
      [(10757, 2), (10758, 2), (10759, 2)])

/-- Fully split scalar CSR row 135425, above 114217. -/
theorem row_135425 : ordinaryPi (FullData.A.row (135425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114217) := ⟨Elkies28.K28R053.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135425 : Fin 149155) 114217
    Elkies28.K28R053.datum150.translatedRoot Elkies28.K28R053.datum151.translatedRoot Elkies28.K28R053.datum152.translatedRoot
    Elkies28.K28R053.datum150.exponent Elkies28.K28R053.datum151.exponent Elkies28.K28R053.datum152.exponent
    Elkies28.K28R053.datum150.root Elkies28.K28R053.datum151.root Elkies28.K28R053.datum152.root
    10767 10768 10769
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum150 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum150 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum151 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum151 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum152 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum152 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10769, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135425) =
      [(10767, 2), (10768, 2), (10769, 2)])

/-- Fully split scalar CSR row 135426, above 114299. -/
theorem row_135426 : ordinaryPi (FullData.A.row (135426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114299) := ⟨Elkies28.K28R053.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135426 : Fin 149155) 114299
    Elkies28.K28R053.datum157.translatedRoot Elkies28.K28R053.datum158.translatedRoot Elkies28.K28R053.datum159.translatedRoot
    Elkies28.K28R053.datum157.exponent Elkies28.K28R053.datum158.exponent Elkies28.K28R053.datum159.exponent
    Elkies28.K28R053.datum157.root Elkies28.K28R053.datum158.root Elkies28.K28R053.datum159.root
    10774 10775 10776
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum157 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum157 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum158 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum158 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum159 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum159 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10776, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135426) =
      [(10774, 2), (10775, 2), (10776, 2)])

/-- Fully split scalar CSR row 135427, above 114311. -/
theorem row_135427 : ordinaryPi (FullData.A.row (135427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114311) := ⟨Elkies28.K28R053.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135427 : Fin 149155) 114311
    Elkies28.K28R053.datum160.translatedRoot Elkies28.K28R053.datum161.translatedRoot Elkies28.K28R053.datum162.translatedRoot
    Elkies28.K28R053.datum160.exponent Elkies28.K28R053.datum161.exponent Elkies28.K28R053.datum162.exponent
    Elkies28.K28R053.datum160.root Elkies28.K28R053.datum161.root Elkies28.K28R053.datum162.root
    10777 10778 10779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum160 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum160 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum161 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum161 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum162 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum162 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135427) =
      [(10777, 2), (10778, 2), (10779, 2)])

/-- Fully split scalar CSR row 135428, above 114371. -/
theorem row_135428 : ordinaryPi (FullData.A.row (135428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114371) := ⟨Elkies28.K28R053.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135428 : Fin 149155) 114371
    Elkies28.K28R053.datum164.translatedRoot Elkies28.K28R053.datum165.translatedRoot Elkies28.K28R053.datum166.translatedRoot
    Elkies28.K28R053.datum164.exponent Elkies28.K28R053.datum165.exponent Elkies28.K28R053.datum166.exponent
    Elkies28.K28R053.datum164.root Elkies28.K28R053.datum165.root Elkies28.K28R053.datum166.root
    10781 10782 10783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum164 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum164 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum165 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum165 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum166 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum166 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135428) =
      [(10781, 2), (10782, 2), (10783, 2)])

/-- Fully split scalar CSR row 135429, above 114553. -/
theorem row_135429 : ordinaryPi (FullData.A.row (135429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114553) := ⟨Elkies28.K28R053.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135429 : Fin 149155) 114553
    Elkies28.K28R053.datum175.translatedRoot Elkies28.K28R053.datum176.translatedRoot Elkies28.K28R053.datum177.translatedRoot
    Elkies28.K28R053.datum175.exponent Elkies28.K28R053.datum176.exponent Elkies28.K28R053.datum177.exponent
    Elkies28.K28R053.datum175.root Elkies28.K28R053.datum176.root Elkies28.K28R053.datum177.root
    10792 10793 10794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum175 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum175 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum176 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum176 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum177 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum177 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135429) =
      [(10792, 2), (10793, 2), (10794, 2)])

/-- Fully split scalar CSR row 135430, above 114613. -/
theorem row_135430 : ordinaryPi (FullData.A.row (135430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114613) := ⟨Elkies28.K28R053.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135430 : Fin 149155) 114613
    Elkies28.K28R053.datum182.translatedRoot Elkies28.K28R053.datum183.translatedRoot Elkies28.K28R053.datum184.translatedRoot
    Elkies28.K28R053.datum182.exponent Elkies28.K28R053.datum183.exponent Elkies28.K28R053.datum184.exponent
    Elkies28.K28R053.datum182.root Elkies28.K28R053.datum183.root Elkies28.K28R053.datum184.root
    10799 10800 10801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum182 ∈ Elkies28.K28C053.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum182 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum183 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum183 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum184 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum184 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135430) =
      [(10799, 2), (10800, 2), (10801, 2)])

/-- Fully split scalar CSR row 135431, above 114617. -/
theorem row_135431 : ordinaryPi (FullData.A.row (135431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114617) := ⟨Elkies28.K28R053.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135431 : Fin 149155) 114617
    Elkies28.K28R053.datum185.translatedRoot Elkies28.K28R053.datum186.translatedRoot Elkies28.K28R053.datum187.translatedRoot
    Elkies28.K28R053.datum185.exponent Elkies28.K28R053.datum186.exponent Elkies28.K28R053.datum187.exponent
    Elkies28.K28R053.datum185.root Elkies28.K28R053.datum186.root Elkies28.K28R053.datum187.root
    10802 10803 10804
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum185 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum185 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum186 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum186 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum187 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum187 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10804, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135431) =
      [(10802, 2), (10803, 2), (10804, 2)])

/-- Fully split scalar CSR row 135432, above 114671. -/
theorem row_135432 : ordinaryPi (FullData.A.row (135432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114671) := ⟨Elkies28.K28R053.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135432 : Fin 149155) 114671
    Elkies28.K28R053.datum191.translatedRoot Elkies28.K28R053.datum192.translatedRoot Elkies28.K28R053.datum193.translatedRoot
    Elkies28.K28R053.datum191.exponent Elkies28.K28R053.datum192.exponent Elkies28.K28R053.datum193.exponent
    Elkies28.K28R053.datum191.root Elkies28.K28R053.datum192.root Elkies28.K28R053.datum193.root
    10808 10809 10810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum191 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum191 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum192 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum192 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum193 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum193 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135432) =
      [(10808, 2), (10809, 2), (10810, 2)])

/-- Fully split scalar CSR row 135433, above 114689. -/
theorem row_135433 : ordinaryPi (FullData.A.row (135433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114689) := ⟨Elkies28.K28R053.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135433 : Fin 149155) 114689
    Elkies28.K28R053.datum195.translatedRoot Elkies28.K28R053.datum196.translatedRoot Elkies28.K28R053.datum197.translatedRoot
    Elkies28.K28R053.datum195.exponent Elkies28.K28R053.datum196.exponent Elkies28.K28R053.datum197.exponent
    Elkies28.K28R053.datum195.root Elkies28.K28R053.datum196.root Elkies28.K28R053.datum197.root
    10812 10813 10814
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum195 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum195 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum196 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum196 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum197 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum197 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10814, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135433) =
      [(10812, 2), (10813, 2), (10814, 2)])

/-- Fully split scalar CSR row 135434, above 114781. -/
theorem row_135434 : ordinaryPi (FullData.A.row (135434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114781) := ⟨Elkies28.K28R054.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135434 : Fin 149155) 114781
    Elkies28.K28R054.datum003.translatedRoot Elkies28.K28R054.datum004.translatedRoot Elkies28.K28R054.datum005.translatedRoot
    Elkies28.K28R054.datum003.exponent Elkies28.K28R054.datum004.exponent Elkies28.K28R054.datum005.exponent
    Elkies28.K28R054.datum003.root Elkies28.K28R054.datum004.root Elkies28.K28R054.datum005.root
    10820 10821 10822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum003 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum003 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum004 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum004 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum005 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum005 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135434) =
      [(10820, 2), (10821, 2), (10822, 2)])

/-- Fully split scalar CSR row 135435, above 114797. -/
theorem row_135435 : ordinaryPi (FullData.A.row (135435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114797) := ⟨Elkies28.K28R054.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135435 : Fin 149155) 114797
    Elkies28.K28R054.datum006.translatedRoot Elkies28.K28R054.datum007.translatedRoot Elkies28.K28R054.datum008.translatedRoot
    Elkies28.K28R054.datum006.exponent Elkies28.K28R054.datum007.exponent Elkies28.K28R054.datum008.exponent
    Elkies28.K28R054.datum006.root Elkies28.K28R054.datum007.root Elkies28.K28R054.datum008.root
    10823 10824 10825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum006 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum006 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum007 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum007 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum008 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum008 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135435) =
      [(10823, 2), (10824, 2), (10825, 2)])

/-- Fully split scalar CSR row 135436, above 114809. -/
theorem row_135436 : ordinaryPi (FullData.A.row (135436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114809) := ⟨Elkies28.K28R054.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135436 : Fin 149155) 114809
    Elkies28.K28R054.datum009.translatedRoot Elkies28.K28R054.datum010.translatedRoot Elkies28.K28R054.datum011.translatedRoot
    Elkies28.K28R054.datum009.exponent Elkies28.K28R054.datum010.exponent Elkies28.K28R054.datum011.exponent
    Elkies28.K28R054.datum009.root Elkies28.K28R054.datum010.root Elkies28.K28R054.datum011.root
    10826 10827 10828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum009 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum009 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum010 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum010 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum011 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum011 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135436) =
      [(10826, 2), (10827, 2), (10828, 2)])

/-- Fully split scalar CSR row 135437, above 114827. -/
theorem row_135437 : ordinaryPi (FullData.A.row (135437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114827) := ⟨Elkies28.K28R054.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135437 : Fin 149155) 114827
    Elkies28.K28R054.datum012.translatedRoot Elkies28.K28R054.datum013.translatedRoot Elkies28.K28R054.datum014.translatedRoot
    Elkies28.K28R054.datum012.exponent Elkies28.K28R054.datum013.exponent Elkies28.K28R054.datum014.exponent
    Elkies28.K28R054.datum012.root Elkies28.K28R054.datum013.root Elkies28.K28R054.datum014.root
    10829 10830 10831
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum012 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum012 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum013 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum013 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum014 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum014 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10831, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135437) =
      [(10829, 2), (10830, 2), (10831, 2)])

/-- Fully split scalar CSR row 135438, above 114883. -/
theorem row_135438 : ordinaryPi (FullData.A.row (135438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 114883) := ⟨Elkies28.K28R054.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135438 : Fin 149155) 114883
    Elkies28.K28R054.datum018.translatedRoot Elkies28.K28R054.datum019.translatedRoot Elkies28.K28R054.datum020.translatedRoot
    Elkies28.K28R054.datum018.exponent Elkies28.K28R054.datum019.exponent Elkies28.K28R054.datum020.exponent
    Elkies28.K28R054.datum018.root Elkies28.K28R054.datum019.root Elkies28.K28R054.datum020.root
    10835 10836 10837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum018 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum018 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum019 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum019 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum020 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum020 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135438) =
      [(10835, 2), (10836, 2), (10837, 2)])

/-- Fully split scalar CSR row 135439, above 115079. -/
theorem row_135439 : ordinaryPi (FullData.A.row (135439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115079) := ⟨Elkies28.K28R054.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135439 : Fin 149155) 115079
    Elkies28.K28R054.datum031.translatedRoot Elkies28.K28R054.datum032.translatedRoot Elkies28.K28R054.datum033.translatedRoot
    Elkies28.K28R054.datum031.exponent Elkies28.K28R054.datum032.exponent Elkies28.K28R054.datum033.exponent
    Elkies28.K28R054.datum031.root Elkies28.K28R054.datum032.root Elkies28.K28R054.datum033.root
    10848 10849 10850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum031 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum031 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum032 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum032 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum033 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum033 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135439) =
      [(10848, 2), (10849, 2), (10850, 2)])

/-- Fully split scalar CSR row 135440, above 115127. -/
theorem row_135440 : ordinaryPi (FullData.A.row (135440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115127) := ⟨Elkies28.K28R054.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135440 : Fin 149155) 115127
    Elkies28.K28R054.datum035.translatedRoot Elkies28.K28R054.datum036.translatedRoot Elkies28.K28R054.datum037.translatedRoot
    Elkies28.K28R054.datum035.exponent Elkies28.K28R054.datum036.exponent Elkies28.K28R054.datum037.exponent
    Elkies28.K28R054.datum035.root Elkies28.K28R054.datum036.root Elkies28.K28R054.datum037.root
    10852 10853 10854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum035 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum035 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum036 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum036 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum037 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum037 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135440) =
      [(10852, 2), (10853, 2), (10854, 2)])

/-- Fully split scalar CSR row 135441, above 115133. -/
theorem row_135441 : ordinaryPi (FullData.A.row (135441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115133) := ⟨Elkies28.K28R054.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135441 : Fin 149155) 115133
    Elkies28.K28R054.datum038.translatedRoot Elkies28.K28R054.datum039.translatedRoot Elkies28.K28R054.datum040.translatedRoot
    Elkies28.K28R054.datum038.exponent Elkies28.K28R054.datum039.exponent Elkies28.K28R054.datum040.exponent
    Elkies28.K28R054.datum038.root Elkies28.K28R054.datum039.root Elkies28.K28R054.datum040.root
    10855 10856 10857
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum038 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum038 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum039 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum039 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum040 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum040 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10857, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135441) =
      [(10855, 2), (10856, 2), (10857, 2)])

/-- Fully split scalar CSR row 135442, above 115151. -/
theorem row_135442 : ordinaryPi (FullData.A.row (135442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115151) := ⟨Elkies28.K28R054.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135442 : Fin 149155) 115151
    Elkies28.K28R054.datum041.translatedRoot Elkies28.K28R054.datum042.translatedRoot Elkies28.K28R054.datum043.translatedRoot
    Elkies28.K28R054.datum041.exponent Elkies28.K28R054.datum042.exponent Elkies28.K28R054.datum043.exponent
    Elkies28.K28R054.datum041.root Elkies28.K28R054.datum042.root Elkies28.K28R054.datum043.root
    10858 10859 10860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum041 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum041 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum042 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum042 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135442) =
      [(10858, 2), (10859, 2), (10860, 2)])

/-- Fully split scalar CSR row 135443, above 115153. -/
theorem row_135443 : ordinaryPi (FullData.A.row (135443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115153) := ⟨Elkies28.K28R054.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135443 : Fin 149155) 115153
    Elkies28.K28R054.datum044.translatedRoot Elkies28.K28R054.datum045.translatedRoot Elkies28.K28R054.datum046.translatedRoot
    Elkies28.K28R054.datum044.exponent Elkies28.K28R054.datum045.exponent Elkies28.K28R054.datum046.exponent
    Elkies28.K28R054.datum044.root Elkies28.K28R054.datum045.root Elkies28.K28R054.datum046.root
    10861 10862 10863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum044 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum044 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum045 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum045 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum046 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum046 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135443) =
      [(10861, 2), (10862, 2), (10863, 2)])

/-- Fully split scalar CSR row 135444, above 115183. -/
theorem row_135444 : ordinaryPi (FullData.A.row (135444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115183) := ⟨Elkies28.K28R054.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135444 : Fin 149155) 115183
    Elkies28.K28R054.datum048.translatedRoot Elkies28.K28R054.datum049.translatedRoot Elkies28.K28R054.datum050.translatedRoot
    Elkies28.K28R054.datum048.exponent Elkies28.K28R054.datum049.exponent Elkies28.K28R054.datum050.exponent
    Elkies28.K28R054.datum048.root Elkies28.K28R054.datum049.root Elkies28.K28R054.datum050.root
    10865 10866 10867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum048 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum048 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum049 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum049 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum050 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum050 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135444) =
      [(10865, 2), (10866, 2), (10867, 2)])

/-- Fully split scalar CSR row 135445, above 115211. -/
theorem row_135445 : ordinaryPi (FullData.A.row (135445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 115211) := ⟨Elkies28.K28R054.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135445 : Fin 149155) 115211
    Elkies28.K28R054.datum051.translatedRoot Elkies28.K28R054.datum052.translatedRoot Elkies28.K28R054.datum053.translatedRoot
    Elkies28.K28R054.datum051.exponent Elkies28.K28R054.datum052.exponent Elkies28.K28R054.datum053.exponent
    Elkies28.K28R054.datum051.root Elkies28.K28R054.datum052.root Elkies28.K28R054.datum053.root
    10868 10869 10870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum051 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum051 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum052 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum052 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum053 ∈ Elkies28.K28C054.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum053 ∈ Elkies28.K28T00N006.rawData := by
        rw [Elkies28.K28T00N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨10870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135445) =
      [(10868, 2), (10869, 2), (10870, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
