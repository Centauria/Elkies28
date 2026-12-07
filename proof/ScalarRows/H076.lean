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
/-- Fully split scalar CSR row 141246, above 553481. -/
theorem row_141246 : ordinaryPi (FullData.A.row (141246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 553481) := ⟨Elkies28.K28Q070.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141246 : Fin 149155) 553481
    Elkies28.K28Q070.datum059.translatedRoot Elkies28.K28Q070.datum060.translatedRoot Elkies28.K28Q070.datum061.translatedRoot
    Elkies28.K28Q070.datum059.exponent Elkies28.K28Q070.datum060.exponent Elkies28.K28Q070.datum061.exponent
    Elkies28.K28Q070.datum059.root Elkies28.K28Q070.datum060.root Elkies28.K28Q070.datum061.root
    45476 45477 45478
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum059 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum059 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum059 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum060 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum060 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum061 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum061 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum061 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45478, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141246) =
      [(45476, 2), (45477, 2), (45478, 2)])

/-- Fully split scalar CSR row 141247, above 553529. -/
theorem row_141247 : ordinaryPi (FullData.A.row (141247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 553529) := ⟨Elkies28.K28Q070.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141247 : Fin 149155) 553529
    Elkies28.K28Q070.datum064.translatedRoot Elkies28.K28Q070.datum065.translatedRoot Elkies28.K28Q070.datum066.translatedRoot
    Elkies28.K28Q070.datum064.exponent Elkies28.K28Q070.datum065.exponent Elkies28.K28Q070.datum066.exponent
    Elkies28.K28Q070.datum064.root Elkies28.K28Q070.datum065.root Elkies28.K28Q070.datum066.root
    45481 45482 45483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum064 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum064 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum065 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum065 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum066 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum066 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141247) =
      [(45481, 2), (45482, 2), (45483, 2)])

/-- Fully split scalar CSR row 141248, above 553699. -/
theorem row_141248 : ordinaryPi (FullData.A.row (141248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 553699) := ⟨Elkies28.K28Q070.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141248 : Fin 149155) 553699
    Elkies28.K28Q070.datum075.translatedRoot Elkies28.K28Q070.datum076.translatedRoot Elkies28.K28Q070.datum077.translatedRoot
    Elkies28.K28Q070.datum075.exponent Elkies28.K28Q070.datum076.exponent Elkies28.K28Q070.datum077.exponent
    Elkies28.K28Q070.datum075.root Elkies28.K28Q070.datum076.root Elkies28.K28Q070.datum077.root
    45492 45493 45494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum075 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum075 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum076 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum076 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum077 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum077 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141248) =
      [(45492, 2), (45493, 2), (45494, 2)])

/-- Fully split scalar CSR row 141249, above 553703. -/
theorem row_141249 : ordinaryPi (FullData.A.row (141249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 553703) := ⟨Elkies28.K28Q070.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141249 : Fin 149155) 553703
    Elkies28.K28Q070.datum078.translatedRoot Elkies28.K28Q070.datum079.translatedRoot Elkies28.K28Q070.datum080.translatedRoot
    Elkies28.K28Q070.datum078.exponent Elkies28.K28Q070.datum079.exponent Elkies28.K28Q070.datum080.exponent
    Elkies28.K28Q070.datum078.root Elkies28.K28Q070.datum079.root Elkies28.K28Q070.datum080.root
    45495 45496 45497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum078 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum078 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum079 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum079 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum079 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum080 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum080 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum080 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141249) =
      [(45495, 2), (45496, 2), (45497, 2)])

/-- Fully split scalar CSR row 141250, above 553769. -/
theorem row_141250 : ordinaryPi (FullData.A.row (141250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 553769) := ⟨Elkies28.K28Q070.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141250 : Fin 149155) 553769
    Elkies28.K28Q070.datum085.translatedRoot Elkies28.K28Q070.datum086.translatedRoot Elkies28.K28Q070.datum087.translatedRoot
    Elkies28.K28Q070.datum085.exponent Elkies28.K28Q070.datum086.exponent Elkies28.K28Q070.datum087.exponent
    Elkies28.K28Q070.datum085.root Elkies28.K28Q070.datum086.root Elkies28.K28Q070.datum087.root
    45502 45503 45504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum085 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum085 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum086 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum086 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum087 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum087 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141250) =
      [(45502, 2), (45503, 2), (45504, 2)])

/-- Fully split scalar CSR row 141251, above 553867. -/
theorem row_141251 : ordinaryPi (FullData.A.row (141251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 553867) := ⟨Elkies28.K28Q070.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141251 : Fin 149155) 553867
    Elkies28.K28Q070.datum089.translatedRoot Elkies28.K28Q070.datum090.translatedRoot Elkies28.K28Q070.datum091.translatedRoot
    Elkies28.K28Q070.datum089.exponent Elkies28.K28Q070.datum090.exponent Elkies28.K28Q070.datum091.exponent
    Elkies28.K28Q070.datum089.root Elkies28.K28Q070.datum090.root Elkies28.K28Q070.datum091.root
    45506 45507 45508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum089 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum089 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum090 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum090 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum090 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum091 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum091 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141251) =
      [(45506, 2), (45507, 2), (45508, 2)])

/-- Fully split scalar CSR row 141252, above 554087. -/
theorem row_141252 : ordinaryPi (FullData.A.row (141252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 554087) := ⟨Elkies28.K28Q070.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141252 : Fin 149155) 554087
    Elkies28.K28Q070.datum103.translatedRoot Elkies28.K28Q070.datum104.translatedRoot Elkies28.K28Q070.datum105.translatedRoot
    Elkies28.K28Q070.datum103.exponent Elkies28.K28Q070.datum104.exponent Elkies28.K28Q070.datum105.exponent
    Elkies28.K28Q070.datum103.root Elkies28.K28Q070.datum104.root Elkies28.K28Q070.datum105.root
    45520 45521 45522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum103 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum103 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum104 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum104 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum104 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum105 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum105 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141252) =
      [(45520, 2), (45521, 2), (45522, 2)])

/-- Fully split scalar CSR row 141253, above 554129. -/
theorem row_141253 : ordinaryPi (FullData.A.row (141253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 554129) := ⟨Elkies28.K28Q070.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141253 : Fin 149155) 554129
    Elkies28.K28Q070.datum108.translatedRoot Elkies28.K28Q070.datum109.translatedRoot Elkies28.K28Q070.datum110.translatedRoot
    Elkies28.K28Q070.datum108.exponent Elkies28.K28Q070.datum109.exponent Elkies28.K28Q070.datum110.exponent
    Elkies28.K28Q070.datum108.root Elkies28.K28Q070.datum109.root Elkies28.K28Q070.datum110.root
    45525 45526 45527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum108 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum108 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum109 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum109 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum109 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum110 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum110 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141253) =
      [(45525, 2), (45526, 2), (45527, 2)])

/-- Fully split scalar CSR row 141254, above 554137. -/
theorem row_141254 : ordinaryPi (FullData.A.row (141254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 554137) := ⟨Elkies28.K28Q070.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141254 : Fin 149155) 554137
    Elkies28.K28Q070.datum111.translatedRoot Elkies28.K28Q070.datum112.translatedRoot Elkies28.K28Q070.datum113.translatedRoot
    Elkies28.K28Q070.datum111.exponent Elkies28.K28Q070.datum112.exponent Elkies28.K28Q070.datum113.exponent
    Elkies28.K28Q070.datum111.root Elkies28.K28Q070.datum112.root Elkies28.K28Q070.datum113.root
    45528 45529 45530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum111 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum111 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum111 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum112 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum112 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum113 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum113 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum113 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141254) =
      [(45528, 2), (45529, 2), (45530, 2)])

/-- Fully split scalar CSR row 141255, above 554467. -/
theorem row_141255 : ordinaryPi (FullData.A.row (141255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 554467) := ⟨Elkies28.K28Q070.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141255 : Fin 149155) 554467
    Elkies28.K28Q070.datum130.translatedRoot Elkies28.K28Q070.datum131.translatedRoot Elkies28.K28Q070.datum132.translatedRoot
    Elkies28.K28Q070.datum130.exponent Elkies28.K28Q070.datum131.exponent Elkies28.K28Q070.datum132.exponent
    Elkies28.K28Q070.datum130.root Elkies28.K28Q070.datum131.root Elkies28.K28Q070.datum132.root
    45547 45548 45549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum130 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum130 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum131 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum131 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum132 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum132 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141255) =
      [(45547, 2), (45548, 2), (45549, 2)])

/-- Fully split scalar CSR row 141256, above 554531. -/
theorem row_141256 : ordinaryPi (FullData.A.row (141256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 554531) := ⟨Elkies28.K28Q070.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141256 : Fin 149155) 554531
    Elkies28.K28Q070.datum134.translatedRoot Elkies28.K28Q070.datum135.translatedRoot Elkies28.K28Q070.datum136.translatedRoot
    Elkies28.K28Q070.datum134.exponent Elkies28.K28Q070.datum135.exponent Elkies28.K28Q070.datum136.exponent
    Elkies28.K28Q070.datum134.root Elkies28.K28Q070.datum135.root Elkies28.K28Q070.datum136.root
    45551 45552 45553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum134 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum134 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum135 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum135 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum136 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum136 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141256) =
      [(45551, 2), (45552, 2), (45553, 2)])

/-- Fully split scalar CSR row 141257, above 554611. -/
theorem row_141257 : ordinaryPi (FullData.A.row (141257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 554611) := ⟨Elkies28.K28Q070.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141257 : Fin 149155) 554611
    Elkies28.K28Q070.datum140.translatedRoot Elkies28.K28Q070.datum141.translatedRoot Elkies28.K28Q070.datum142.translatedRoot
    Elkies28.K28Q070.datum140.exponent Elkies28.K28Q070.datum141.exponent Elkies28.K28Q070.datum142.exponent
    Elkies28.K28Q070.datum140.root Elkies28.K28Q070.datum141.root Elkies28.K28Q070.datum142.root
    45557 45558 45559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum140 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum140 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum140 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum141 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum141 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum142 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum142 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141257) =
      [(45557, 2), (45558, 2), (45559, 2)])

/-- Fully split scalar CSR row 141258, above 554639. -/
theorem row_141258 : ordinaryPi (FullData.A.row (141258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 554639) := ⟨Elkies28.K28Q070.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141258 : Fin 149155) 554639
    Elkies28.K28Q070.datum144.translatedRoot Elkies28.K28Q070.datum145.translatedRoot Elkies28.K28Q070.datum146.translatedRoot
    Elkies28.K28Q070.datum144.exponent Elkies28.K28Q070.datum145.exponent Elkies28.K28Q070.datum146.exponent
    Elkies28.K28Q070.datum144.root Elkies28.K28Q070.datum145.root Elkies28.K28Q070.datum146.root
    45561 45562 45563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum144 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum144 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum145 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum145 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum146 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum146 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141258) =
      [(45561, 2), (45562, 2), (45563, 2)])

/-- Fully split scalar CSR row 141259, above 554753. -/
theorem row_141259 : ordinaryPi (FullData.A.row (141259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 554753) := ⟨Elkies28.K28Q070.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141259 : Fin 149155) 554753
    Elkies28.K28Q070.datum155.translatedRoot Elkies28.K28Q070.datum156.translatedRoot Elkies28.K28Q070.datum157.translatedRoot
    Elkies28.K28Q070.datum155.exponent Elkies28.K28Q070.datum156.exponent Elkies28.K28Q070.datum157.exponent
    Elkies28.K28Q070.datum155.root Elkies28.K28Q070.datum156.root Elkies28.K28Q070.datum157.root
    45572 45573 45574
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum155 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum155 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum156 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum156 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum157 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum157 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum157 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45574, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141259) =
      [(45572, 2), (45573, 2), (45574, 2)])

/-- Fully split scalar CSR row 141260, above 554767. -/
theorem row_141260 : ordinaryPi (FullData.A.row (141260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 554767) := ⟨Elkies28.K28Q070.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141260 : Fin 149155) 554767
    Elkies28.K28Q070.datum159.translatedRoot Elkies28.K28Q070.datum160.translatedRoot Elkies28.K28Q070.datum161.translatedRoot
    Elkies28.K28Q070.datum159.exponent Elkies28.K28Q070.datum160.exponent Elkies28.K28Q070.datum161.exponent
    Elkies28.K28Q070.datum159.root Elkies28.K28Q070.datum160.root Elkies28.K28Q070.datum161.root
    45576 45577 45578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum159 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum159 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum160 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum160 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum161 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum161 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141260) =
      [(45576, 2), (45577, 2), (45578, 2)])

/-- Fully split scalar CSR row 141261, above 554789. -/
theorem row_141261 : ordinaryPi (FullData.A.row (141261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 554789) := ⟨Elkies28.K28Q070.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141261 : Fin 149155) 554789
    Elkies28.K28Q070.datum163.translatedRoot Elkies28.K28Q070.datum164.translatedRoot Elkies28.K28Q070.datum165.translatedRoot
    Elkies28.K28Q070.datum163.exponent Elkies28.K28Q070.datum164.exponent Elkies28.K28Q070.datum165.exponent
    Elkies28.K28Q070.datum163.root Elkies28.K28Q070.datum164.root Elkies28.K28Q070.datum165.root
    45580 45581 45582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum163 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum163 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum164 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum164 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum164 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum165 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum165 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141261) =
      [(45580, 2), (45581, 2), (45582, 2)])

/-- Fully split scalar CSR row 141262, above 555119. -/
theorem row_141262 : ordinaryPi (FullData.A.row (141262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 555119) := ⟨Elkies28.K28Q070.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141262 : Fin 149155) 555119
    Elkies28.K28Q070.datum185.translatedRoot Elkies28.K28Q070.datum186.translatedRoot Elkies28.K28Q070.datum187.translatedRoot
    Elkies28.K28Q070.datum185.exponent Elkies28.K28Q070.datum186.exponent Elkies28.K28Q070.datum187.exponent
    Elkies28.K28Q070.datum185.root Elkies28.K28Q070.datum186.root Elkies28.K28Q070.datum187.root
    45602 45603 45604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum185 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum185 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum185 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum186 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum186 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum187 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum187 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141262) =
      [(45602, 2), (45603, 2), (45604, 2)])

/-- Fully split scalar CSR row 141263, above 555167. -/
theorem row_141263 : ordinaryPi (FullData.A.row (141263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 555167) := ⟨Elkies28.K28Q070.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141263 : Fin 149155) 555167
    Elkies28.K28Q070.datum188.translatedRoot Elkies28.K28Q070.datum189.translatedRoot Elkies28.K28Q070.datum190.translatedRoot
    Elkies28.K28Q070.datum188.exponent Elkies28.K28Q070.datum189.exponent Elkies28.K28Q070.datum190.exponent
    Elkies28.K28Q070.datum188.root Elkies28.K28Q070.datum189.root Elkies28.K28Q070.datum190.root
    45605 45606 45607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum188 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum188 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum189 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum189 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum190 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum190 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141263) =
      [(45605, 2), (45606, 2), (45607, 2)])

/-- Fully split scalar CSR row 141264, above 555391. -/
theorem row_141264 : ordinaryPi (FullData.A.row (141264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 555391) := ⟨Elkies28.K28Q070.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141264 : Fin 149155) 555391
    Elkies28.K28Q070.datum201.translatedRoot Elkies28.K28Q070.datum202.translatedRoot Elkies28.K28Q070.datum203.translatedRoot
    Elkies28.K28Q070.datum201.exponent Elkies28.K28Q070.datum202.exponent Elkies28.K28Q070.datum203.exponent
    Elkies28.K28Q070.datum201.root Elkies28.K28Q070.datum202.root Elkies28.K28Q070.datum203.root
    45618 45619 45620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum201 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum201 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum201 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum202 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum202 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum203 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum203 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141264) =
      [(45618, 2), (45619, 2), (45620, 2)])

/-- Fully split scalar CSR row 141265, above 555461. -/
theorem row_141265 : ordinaryPi (FullData.A.row (141265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 555461) := ⟨Elkies28.K28Q070.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141265 : Fin 149155) 555461
    Elkies28.K28Q070.datum205.translatedRoot Elkies28.K28Q070.datum206.translatedRoot Elkies28.K28Q070.datum207.translatedRoot
    Elkies28.K28Q070.datum205.exponent Elkies28.K28Q070.datum206.exponent Elkies28.K28Q070.datum207.exponent
    Elkies28.K28Q070.datum205.root Elkies28.K28Q070.datum206.root Elkies28.K28Q070.datum207.root
    45622 45623 45624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum205 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum205 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum206 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum206 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum207 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum207 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141265) =
      [(45622, 2), (45623, 2), (45624, 2)])

/-- Fully split scalar CSR row 141266, above 555523. -/
theorem row_141266 : ordinaryPi (FullData.A.row (141266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 555523) := ⟨Elkies28.K28Q070.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141266 : Fin 149155) 555523
    Elkies28.K28Q070.datum209.translatedRoot Elkies28.K28Q070.datum210.translatedRoot Elkies28.K28Q070.datum211.translatedRoot
    Elkies28.K28Q070.datum209.exponent Elkies28.K28Q070.datum210.exponent Elkies28.K28Q070.datum211.exponent
    Elkies28.K28Q070.datum209.root Elkies28.K28Q070.datum210.root Elkies28.K28Q070.datum211.root
    45626 45627 45628
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum209 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum209 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum210 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum210 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum211 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum211 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45628, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141266) =
      [(45626, 2), (45627, 2), (45628, 2)])

/-- Fully split scalar CSR row 141267, above 555677. -/
theorem row_141267 : ordinaryPi (FullData.A.row (141267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 555677) := ⟨Elkies28.K28Q070.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141267 : Fin 149155) 555677
    Elkies28.K28Q070.datum217.translatedRoot Elkies28.K28Q070.datum218.translatedRoot Elkies28.K28Q070.datum219.translatedRoot
    Elkies28.K28Q070.datum217.exponent Elkies28.K28Q070.datum218.exponent Elkies28.K28Q070.datum219.exponent
    Elkies28.K28Q070.datum217.root Elkies28.K28Q070.datum218.root Elkies28.K28Q070.datum219.root
    45634 45635 45636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum217 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum217 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum218 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum218 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum219 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum219 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141267) =
      [(45634, 2), (45635, 2), (45636, 2)])

/-- Fully split scalar CSR row 141268, above 555827. -/
theorem row_141268 : ordinaryPi (FullData.A.row (141268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 555827) := ⟨Elkies28.K28Q070.datum225.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141268 : Fin 149155) 555827
    Elkies28.K28Q070.datum225.translatedRoot Elkies28.K28Q070.datum226.translatedRoot Elkies28.K28Q070.datum227.translatedRoot
    Elkies28.K28Q070.datum225.exponent Elkies28.K28Q070.datum226.exponent Elkies28.K28Q070.datum227.exponent
    Elkies28.K28Q070.datum225.root Elkies28.K28Q070.datum226.root Elkies28.K28Q070.datum227.root
    45642 45643 45644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum225 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum225 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum226 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum226 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum227 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum227 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum227 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141268) =
      [(45642, 2), (45643, 2), (45644, 2)])

/-- Fully split scalar CSR row 141269, above 555829. -/
theorem row_141269 : ordinaryPi (FullData.A.row (141269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 555829) := ⟨Elkies28.K28Q070.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141269 : Fin 149155) 555829
    Elkies28.K28Q070.datum228.translatedRoot Elkies28.K28Q070.datum229.translatedRoot Elkies28.K28Q070.datum230.translatedRoot
    Elkies28.K28Q070.datum228.exponent Elkies28.K28Q070.datum229.exponent Elkies28.K28Q070.datum230.exponent
    Elkies28.K28Q070.datum228.root Elkies28.K28Q070.datum229.root Elkies28.K28Q070.datum230.root
    45645 45646 45647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum228 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum228 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum229 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum229 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum229 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum230 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum230 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum230 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141269) =
      [(45645, 2), (45646, 2), (45647, 2)])

/-- Fully split scalar CSR row 141270, above 555967. -/
theorem row_141270 : ordinaryPi (FullData.A.row (141270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 555967) := ⟨Elkies28.K28Q070.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141270 : Fin 149155) 555967
    Elkies28.K28Q070.datum235.translatedRoot Elkies28.K28Q070.datum236.translatedRoot Elkies28.K28Q070.datum237.translatedRoot
    Elkies28.K28Q070.datum235.exponent Elkies28.K28Q070.datum236.exponent Elkies28.K28Q070.datum237.exponent
    Elkies28.K28Q070.datum235.root Elkies28.K28Q070.datum236.root Elkies28.K28Q070.datum237.root
    45652 45653 45654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum235 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum235 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum235 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum236 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum236 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum237 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum237 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141270) =
      [(45652, 2), (45653, 2), (45654, 2)])

/-- Fully split scalar CSR row 141271, above 556067. -/
theorem row_141271 : ordinaryPi (FullData.A.row (141271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556067) := ⟨Elkies28.K28Q070.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141271 : Fin 149155) 556067
    Elkies28.K28Q070.datum239.translatedRoot Elkies28.K28Q070.datum240.translatedRoot Elkies28.K28Q070.datum241.translatedRoot
    Elkies28.K28Q070.datum239.exponent Elkies28.K28Q070.datum240.exponent Elkies28.K28Q070.datum241.exponent
    Elkies28.K28Q070.datum239.root Elkies28.K28Q070.datum240.root Elkies28.K28Q070.datum241.root
    45656 45657 45658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum239 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum239 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum240 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum240 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum241 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum241 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141271) =
      [(45656, 2), (45657, 2), (45658, 2)])

/-- Fully split scalar CSR row 141272, above 556069. -/
theorem row_141272 : ordinaryPi (FullData.A.row (141272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556069) := ⟨Elkies28.K28Q070.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141272 : Fin 149155) 556069
    Elkies28.K28Q070.datum242.translatedRoot Elkies28.K28Q070.datum243.translatedRoot Elkies28.K28Q070.datum244.translatedRoot
    Elkies28.K28Q070.datum242.exponent Elkies28.K28Q070.datum243.exponent Elkies28.K28Q070.datum244.exponent
    Elkies28.K28Q070.datum242.root Elkies28.K28Q070.datum243.root Elkies28.K28Q070.datum244.root
    45659 45660 45661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum242 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum242 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum243 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum243 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum244 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum244 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141272) =
      [(45659, 2), (45660, 2), (45661, 2)])

/-- Fully split scalar CSR row 141273, above 556093. -/
theorem row_141273 : ordinaryPi (FullData.A.row (141273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556093) := ⟨Elkies28.K28Q070.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141273 : Fin 149155) 556093
    Elkies28.K28Q070.datum245.translatedRoot Elkies28.K28Q070.datum246.translatedRoot Elkies28.K28Q070.datum247.translatedRoot
    Elkies28.K28Q070.datum245.exponent Elkies28.K28Q070.datum246.exponent Elkies28.K28Q070.datum247.exponent
    Elkies28.K28Q070.datum245.root Elkies28.K28Q070.datum246.root Elkies28.K28Q070.datum247.root
    45662 45663 45664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum245 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum245 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum246 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum246 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum247 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum247 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141273) =
      [(45662, 2), (45663, 2), (45664, 2)])

/-- Fully split scalar CSR row 141274, above 556351. -/
theorem row_141274 : ordinaryPi (FullData.A.row (141274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556351) := ⟨Elkies28.K28Q070.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141274 : Fin 149155) 556351
    Elkies28.K28Q070.datum260.translatedRoot Elkies28.K28Q070.datum261.translatedRoot Elkies28.K28Q070.datum262.translatedRoot
    Elkies28.K28Q070.datum260.exponent Elkies28.K28Q070.datum261.exponent Elkies28.K28Q070.datum262.exponent
    Elkies28.K28Q070.datum260.root Elkies28.K28Q070.datum261.root Elkies28.K28Q070.datum262.root
    45677 45678 45679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum260 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum260 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum260 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum261 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum261 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum262 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum262 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141274) =
      [(45677, 2), (45678, 2), (45679, 2)])

/-- Fully split scalar CSR row 141275, above 556403. -/
theorem row_141275 : ordinaryPi (FullData.A.row (141275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556403) := ⟨Elkies28.K28Q070.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141275 : Fin 149155) 556403
    Elkies28.K28Q070.datum264.translatedRoot Elkies28.K28Q070.datum265.translatedRoot Elkies28.K28Q070.datum266.translatedRoot
    Elkies28.K28Q070.datum264.exponent Elkies28.K28Q070.datum265.exponent Elkies28.K28Q070.datum266.exponent
    Elkies28.K28Q070.datum264.root Elkies28.K28Q070.datum265.root Elkies28.K28Q070.datum266.root
    45681 45682 45683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum264 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum264 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum265 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum265 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum265 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum266 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum266 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141275) =
      [(45681, 2), (45682, 2), (45683, 2)])

/-- Fully split scalar CSR row 141276, above 556477. -/
theorem row_141276 : ordinaryPi (FullData.A.row (141276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556477) := ⟨Elkies28.K28Q070.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141276 : Fin 149155) 556477
    Elkies28.K28Q070.datum269.translatedRoot Elkies28.K28Q070.datum270.translatedRoot Elkies28.K28Q070.datum271.translatedRoot
    Elkies28.K28Q070.datum269.exponent Elkies28.K28Q070.datum270.exponent Elkies28.K28Q070.datum271.exponent
    Elkies28.K28Q070.datum269.root Elkies28.K28Q070.datum270.root Elkies28.K28Q070.datum271.root
    45686 45687 45688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum269 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum269 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum270 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum270 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum270 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum271 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum271 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum271 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141276) =
      [(45686, 2), (45687, 2), (45688, 2)])

/-- Fully split scalar CSR row 141277, above 556513. -/
theorem row_141277 : ordinaryPi (FullData.A.row (141277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556513) := ⟨Elkies28.K28Q070.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141277 : Fin 149155) 556513
    Elkies28.K28Q070.datum273.translatedRoot Elkies28.K28Q070.datum274.translatedRoot Elkies28.K28Q070.datum275.translatedRoot
    Elkies28.K28Q070.datum273.exponent Elkies28.K28Q070.datum274.exponent Elkies28.K28Q070.datum275.exponent
    Elkies28.K28Q070.datum273.root Elkies28.K28Q070.datum274.root Elkies28.K28Q070.datum275.root
    45690 45691 45692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum273 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum273 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum274 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum274 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum275 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum275 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141277) =
      [(45690, 2), (45691, 2), (45692, 2)])

/-- Fully split scalar CSR row 141278, above 556583. -/
theorem row_141278 : ordinaryPi (FullData.A.row (141278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556583) := ⟨Elkies28.K28Q070.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141278 : Fin 149155) 556583
    Elkies28.K28Q070.datum277.translatedRoot Elkies28.K28Q070.datum278.translatedRoot Elkies28.K28Q070.datum279.translatedRoot
    Elkies28.K28Q070.datum277.exponent Elkies28.K28Q070.datum278.exponent Elkies28.K28Q070.datum279.exponent
    Elkies28.K28Q070.datum277.root Elkies28.K28Q070.datum278.root Elkies28.K28Q070.datum279.root
    45694 45695 45696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum277 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum277 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum277 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum278 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum278 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum278 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum279 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum279 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141278) =
      [(45694, 2), (45695, 2), (45696, 2)])

/-- Fully split scalar CSR row 141279, above 556627. -/
theorem row_141279 : ordinaryPi (FullData.A.row (141279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556627) := ⟨Elkies28.K28Q070.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141279 : Fin 149155) 556627
    Elkies28.K28Q070.datum283.translatedRoot Elkies28.K28Q070.datum284.translatedRoot Elkies28.K28Q070.datum285.translatedRoot
    Elkies28.K28Q070.datum283.exponent Elkies28.K28Q070.datum284.exponent Elkies28.K28Q070.datum285.exponent
    Elkies28.K28Q070.datum283.root Elkies28.K28Q070.datum284.root Elkies28.K28Q070.datum285.root
    45700 45701 45702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum283 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum283 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum284 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum284 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum285 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum285 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141279) =
      [(45700, 2), (45701, 2), (45702, 2)])

/-- Fully split scalar CSR row 141280, above 556651. -/
theorem row_141280 : ordinaryPi (FullData.A.row (141280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556651) := ⟨Elkies28.K28Q070.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141280 : Fin 149155) 556651
    Elkies28.K28Q070.datum287.translatedRoot Elkies28.K28Q070.datum288.translatedRoot Elkies28.K28Q070.datum289.translatedRoot
    Elkies28.K28Q070.datum287.exponent Elkies28.K28Q070.datum288.exponent Elkies28.K28Q070.datum289.exponent
    Elkies28.K28Q070.datum287.root Elkies28.K28Q070.datum288.root Elkies28.K28Q070.datum289.root
    45704 45705 45706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum287 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum287 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum288 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum288 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum289 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum289 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141280) =
      [(45704, 2), (45705, 2), (45706, 2)])

/-- Fully split scalar CSR row 141281, above 556781. -/
theorem row_141281 : ordinaryPi (FullData.A.row (141281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556781) := ⟨Elkies28.K28Q070.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141281 : Fin 149155) 556781
    Elkies28.K28Q070.datum297.translatedRoot Elkies28.K28Q070.datum298.translatedRoot Elkies28.K28Q070.datum299.translatedRoot
    Elkies28.K28Q070.datum297.exponent Elkies28.K28Q070.datum298.exponent Elkies28.K28Q070.datum299.exponent
    Elkies28.K28Q070.datum297.root Elkies28.K28Q070.datum298.root Elkies28.K28Q070.datum299.root
    45714 45715 45716
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum297 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum297 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum297 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum298 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum298 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum299 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum299 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45716, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141281) =
      [(45714, 2), (45715, 2), (45716, 2)])

/-- Fully split scalar CSR row 141282, above 556867. -/
theorem row_141282 : ordinaryPi (FullData.A.row (141282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556867) := ⟨Elkies28.K28Q070.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141282 : Fin 149155) 556867
    Elkies28.K28Q070.datum305.translatedRoot Elkies28.K28Q070.datum306.translatedRoot Elkies28.K28Q070.datum307.translatedRoot
    Elkies28.K28Q070.datum305.exponent Elkies28.K28Q070.datum306.exponent Elkies28.K28Q070.datum307.exponent
    Elkies28.K28Q070.datum305.root Elkies28.K28Q070.datum306.root Elkies28.K28Q070.datum307.root
    45722 45723 45724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum305 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum305 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum306 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum306 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum307 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum307 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141282) =
      [(45722, 2), (45723, 2), (45724, 2)])

/-- Fully split scalar CSR row 141283, above 556891. -/
theorem row_141283 : ordinaryPi (FullData.A.row (141283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556891) := ⟨Elkies28.K28Q070.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141283 : Fin 149155) 556891
    Elkies28.K28Q070.datum308.translatedRoot Elkies28.K28Q070.datum309.translatedRoot Elkies28.K28Q070.datum310.translatedRoot
    Elkies28.K28Q070.datum308.exponent Elkies28.K28Q070.datum309.exponent Elkies28.K28Q070.datum310.exponent
    Elkies28.K28Q070.datum308.root Elkies28.K28Q070.datum309.root Elkies28.K28Q070.datum310.root
    45725 45726 45727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum308 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum308 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum309 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum309 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum310 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum310 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141283) =
      [(45725, 2), (45726, 2), (45727, 2)])

/-- Fully split scalar CSR row 141284, above 556931. -/
theorem row_141284 : ordinaryPi (FullData.A.row (141284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556931) := ⟨Elkies28.K28Q070.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141284 : Fin 149155) 556931
    Elkies28.K28Q070.datum311.translatedRoot Elkies28.K28Q070.datum312.translatedRoot Elkies28.K28Q070.datum313.translatedRoot
    Elkies28.K28Q070.datum311.exponent Elkies28.K28Q070.datum312.exponent Elkies28.K28Q070.datum313.exponent
    Elkies28.K28Q070.datum311.root Elkies28.K28Q070.datum312.root Elkies28.K28Q070.datum313.root
    45728 45729 45730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum311 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum311 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum312 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum312 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum313 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum313 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141284) =
      [(45728, 2), (45729, 2), (45730, 2)])

/-- Fully split scalar CSR row 141285, above 556967. -/
theorem row_141285 : ordinaryPi (FullData.A.row (141285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 556967) := ⟨Elkies28.K28Q070.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141285 : Fin 149155) 556967
    Elkies28.K28Q070.datum317.translatedRoot Elkies28.K28Q070.datum318.translatedRoot Elkies28.K28Q070.datum319.translatedRoot
    Elkies28.K28Q070.datum317.exponent Elkies28.K28Q070.datum318.exponent Elkies28.K28Q070.datum319.exponent
    Elkies28.K28Q070.datum317.root Elkies28.K28Q070.datum318.root Elkies28.K28Q070.datum319.root
    45734 45735 45736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum317 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum317 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum318 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum318 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum319 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum319 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141285) =
      [(45734, 2), (45735, 2), (45736, 2)])

/-- Fully split scalar CSR row 141286, above 557027. -/
theorem row_141286 : ordinaryPi (FullData.A.row (141286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557027) := ⟨Elkies28.K28Q070.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141286 : Fin 149155) 557027
    Elkies28.K28Q070.datum324.translatedRoot Elkies28.K28Q070.datum325.translatedRoot Elkies28.K28Q070.datum326.translatedRoot
    Elkies28.K28Q070.datum324.exponent Elkies28.K28Q070.datum325.exponent Elkies28.K28Q070.datum326.exponent
    Elkies28.K28Q070.datum324.root Elkies28.K28Q070.datum325.root Elkies28.K28Q070.datum326.root
    45741 45742 45743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum324 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum324 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum325 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum325 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum326 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum326 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141286) =
      [(45741, 2), (45742, 2), (45743, 2)])

/-- Fully split scalar CSR row 141287, above 557087. -/
theorem row_141287 : ordinaryPi (FullData.A.row (141287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557087) := ⟨Elkies28.K28Q070.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141287 : Fin 149155) 557087
    Elkies28.K28Q070.datum331.translatedRoot Elkies28.K28Q070.datum332.translatedRoot Elkies28.K28Q070.datum333.translatedRoot
    Elkies28.K28Q070.datum331.exponent Elkies28.K28Q070.datum332.exponent Elkies28.K28Q070.datum333.exponent
    Elkies28.K28Q070.datum331.root Elkies28.K28Q070.datum332.root Elkies28.K28Q070.datum333.root
    45748 45749 45750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum331 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum331 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum332 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum332 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum333 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum333 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141287) =
      [(45748, 2), (45749, 2), (45750, 2)])

/-- Fully split scalar CSR row 141288, above 557159. -/
theorem row_141288 : ordinaryPi (FullData.A.row (141288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557159) := ⟨Elkies28.K28Q070.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141288 : Fin 149155) 557159
    Elkies28.K28Q070.datum336.translatedRoot Elkies28.K28Q070.datum337.translatedRoot Elkies28.K28Q070.datum338.translatedRoot
    Elkies28.K28Q070.datum336.exponent Elkies28.K28Q070.datum337.exponent Elkies28.K28Q070.datum338.exponent
    Elkies28.K28Q070.datum336.root Elkies28.K28Q070.datum337.root Elkies28.K28Q070.datum338.root
    45753 45754 45755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum336 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum336 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum336 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum337 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum337 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum337 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum338 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum338 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141288) =
      [(45753, 2), (45754, 2), (45755, 2)])

/-- Fully split scalar CSR row 141289, above 557197. -/
theorem row_141289 : ordinaryPi (FullData.A.row (141289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557197) := ⟨Elkies28.K28Q070.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141289 : Fin 149155) 557197
    Elkies28.K28Q070.datum339.translatedRoot Elkies28.K28Q070.datum340.translatedRoot Elkies28.K28Q070.datum341.translatedRoot
    Elkies28.K28Q070.datum339.exponent Elkies28.K28Q070.datum340.exponent Elkies28.K28Q070.datum341.exponent
    Elkies28.K28Q070.datum339.root Elkies28.K28Q070.datum340.root Elkies28.K28Q070.datum341.root
    45756 45757 45758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum339 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum339 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum339 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum340 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum340 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum341 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum341 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141289) =
      [(45756, 2), (45757, 2), (45758, 2)])

/-- Fully split scalar CSR row 141290, above 557309. -/
theorem row_141290 : ordinaryPi (FullData.A.row (141290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557309) := ⟨Elkies28.K28Q070.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141290 : Fin 149155) 557309
    Elkies28.K28Q070.datum348.translatedRoot Elkies28.K28Q070.datum349.translatedRoot Elkies28.K28Q070.datum350.translatedRoot
    Elkies28.K28Q070.datum348.exponent Elkies28.K28Q070.datum349.exponent Elkies28.K28Q070.datum350.exponent
    Elkies28.K28Q070.datum348.root Elkies28.K28Q070.datum349.root Elkies28.K28Q070.datum350.root
    45765 45766 45767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum348 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum348 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum349 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum349 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum350 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum350 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141290) =
      [(45765, 2), (45766, 2), (45767, 2)])

/-- Fully split scalar CSR row 141291, above 557371. -/
theorem row_141291 : ordinaryPi (FullData.A.row (141291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557371) := ⟨Elkies28.K28Q070.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141291 : Fin 149155) 557371
    Elkies28.K28Q070.datum353.translatedRoot Elkies28.K28Q070.datum354.translatedRoot Elkies28.K28Q070.datum355.translatedRoot
    Elkies28.K28Q070.datum353.exponent Elkies28.K28Q070.datum354.exponent Elkies28.K28Q070.datum355.exponent
    Elkies28.K28Q070.datum353.root Elkies28.K28Q070.datum354.root Elkies28.K28Q070.datum355.root
    45770 45771 45772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum353 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum353 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum354 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum354 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum355 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum355 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141291) =
      [(45770, 2), (45771, 2), (45772, 2)])

/-- Fully split scalar CSR row 141292, above 557377. -/
theorem row_141292 : ordinaryPi (FullData.A.row (141292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557377) := ⟨Elkies28.K28Q070.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141292 : Fin 149155) 557377
    Elkies28.K28Q070.datum356.translatedRoot Elkies28.K28Q070.datum357.translatedRoot Elkies28.K28Q070.datum358.translatedRoot
    Elkies28.K28Q070.datum356.exponent Elkies28.K28Q070.datum357.exponent Elkies28.K28Q070.datum358.exponent
    Elkies28.K28Q070.datum356.root Elkies28.K28Q070.datum357.root Elkies28.K28Q070.datum358.root
    45773 45774 45775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum356 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum356 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum357 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum357 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum358 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum358 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum358 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141292) =
      [(45773, 2), (45774, 2), (45775, 2)])

/-- Fully split scalar CSR row 141293, above 557483. -/
theorem row_141293 : ordinaryPi (FullData.A.row (141293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557483) := ⟨Elkies28.K28Q070.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141293 : Fin 149155) 557483
    Elkies28.K28Q070.datum361.translatedRoot Elkies28.K28Q070.datum362.translatedRoot Elkies28.K28Q070.datum363.translatedRoot
    Elkies28.K28Q070.datum361.exponent Elkies28.K28Q070.datum362.exponent Elkies28.K28Q070.datum363.exponent
    Elkies28.K28Q070.datum361.root Elkies28.K28Q070.datum362.root Elkies28.K28Q070.datum363.root
    45778 45779 45780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum361 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum361 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum362 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum362 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum363 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum363 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141293) =
      [(45778, 2), (45779, 2), (45780, 2)])

/-- Fully split scalar CSR row 141294, above 557519. -/
theorem row_141294 : ordinaryPi (FullData.A.row (141294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557519) := ⟨Elkies28.K28Q070.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141294 : Fin 149155) 557519
    Elkies28.K28Q070.datum365.translatedRoot Elkies28.K28Q070.datum366.translatedRoot Elkies28.K28Q070.datum367.translatedRoot
    Elkies28.K28Q070.datum365.exponent Elkies28.K28Q070.datum366.exponent Elkies28.K28Q070.datum367.exponent
    Elkies28.K28Q070.datum365.root Elkies28.K28Q070.datum366.root Elkies28.K28Q070.datum367.root
    45782 45783 45784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum365 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum365 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum366 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum366 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum367 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum367 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141294) =
      [(45782, 2), (45783, 2), (45784, 2)])

/-- Fully split scalar CSR row 141295, above 557537. -/
theorem row_141295 : ordinaryPi (FullData.A.row (141295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557537) := ⟨Elkies28.K28Q070.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141295 : Fin 149155) 557537
    Elkies28.K28Q070.datum369.translatedRoot Elkies28.K28Q070.datum370.translatedRoot Elkies28.K28Q070.datum371.translatedRoot
    Elkies28.K28Q070.datum369.exponent Elkies28.K28Q070.datum370.exponent Elkies28.K28Q070.datum371.exponent
    Elkies28.K28Q070.datum369.root Elkies28.K28Q070.datum370.root Elkies28.K28Q070.datum371.root
    45786 45787 45788
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum369 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum369 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum370 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum370 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum371 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum371 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45788, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141295) =
      [(45786, 2), (45787, 2), (45788, 2)])

/-- Fully split scalar CSR row 141296, above 557729. -/
theorem row_141296 : ordinaryPi (FullData.A.row (141296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557729) := ⟨Elkies28.K28Q070.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141296 : Fin 149155) 557729
    Elkies28.K28Q070.datum379.translatedRoot Elkies28.K28Q070.datum380.translatedRoot Elkies28.K28Q070.datum381.translatedRoot
    Elkies28.K28Q070.datum379.exponent Elkies28.K28Q070.datum380.exponent Elkies28.K28Q070.datum381.exponent
    Elkies28.K28Q070.datum379.root Elkies28.K28Q070.datum380.root Elkies28.K28Q070.datum381.root
    45796 45797 45798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum379 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum379 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum379 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum380 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum380 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum380 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum381 ∈ Elkies28.K28C228.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum381 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum381 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141296) =
      [(45796, 2), (45797, 2), (45798, 2)])

/-- Fully split scalar CSR row 141297, above 557861. -/
theorem row_141297 : ordinaryPi (FullData.A.row (141297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 557861) := ⟨Elkies28.K28Q070.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141297 : Fin 149155) 557861
    Elkies28.K28Q070.datum391.translatedRoot Elkies28.K28Q070.datum392.translatedRoot Elkies28.K28Q070.datum393.translatedRoot
    Elkies28.K28Q070.datum391.exponent Elkies28.K28Q070.datum392.exponent Elkies28.K28Q070.datum393.exponent
    Elkies28.K28Q070.datum391.root Elkies28.K28Q070.datum392.root Elkies28.K28Q070.datum393.root
    45808 45809 45810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum391 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum391 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum392 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum392 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum393 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum393 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum393 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141297) =
      [(45808, 2), (45809, 2), (45810, 2)])

/-- Fully split scalar CSR row 141298, above 558179. -/
theorem row_141298 : ordinaryPi (FullData.A.row (141298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 558179) := ⟨Elkies28.K28Q071.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141298 : Fin 149155) 558179
    Elkies28.K28Q071.datum006.translatedRoot Elkies28.K28Q071.datum007.translatedRoot Elkies28.K28Q071.datum008.translatedRoot
    Elkies28.K28Q071.datum006.exponent Elkies28.K28Q071.datum007.exponent Elkies28.K28Q071.datum008.exponent
    Elkies28.K28Q071.datum006.root Elkies28.K28Q071.datum007.root Elkies28.K28Q071.datum008.root
    45823 45824 45825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum006 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum006 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum006 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum007 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum007 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum008 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum008 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum008 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141298) =
      [(45823, 2), (45824, 2), (45825, 2)])

/-- Fully split scalar CSR row 141299, above 558197. -/
theorem row_141299 : ordinaryPi (FullData.A.row (141299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 558197) := ⟨Elkies28.K28Q071.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141299 : Fin 149155) 558197
    Elkies28.K28Q071.datum009.translatedRoot Elkies28.K28Q071.datum010.translatedRoot Elkies28.K28Q071.datum011.translatedRoot
    Elkies28.K28Q071.datum009.exponent Elkies28.K28Q071.datum010.exponent Elkies28.K28Q071.datum011.exponent
    Elkies28.K28Q071.datum009.root Elkies28.K28Q071.datum010.root Elkies28.K28Q071.datum011.root
    45826 45827 45828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum009 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum009 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum010 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum010 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum010 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum011 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum011 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum011 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141299) =
      [(45826, 2), (45827, 2), (45828, 2)])

/-- Fully split scalar CSR row 141300, above 558457. -/
theorem row_141300 : ordinaryPi (FullData.A.row (141300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 558457) := ⟨Elkies28.K28Q071.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141300 : Fin 149155) 558457
    Elkies28.K28Q071.datum018.translatedRoot Elkies28.K28Q071.datum019.translatedRoot Elkies28.K28Q071.datum020.translatedRoot
    Elkies28.K28Q071.datum018.exponent Elkies28.K28Q071.datum019.exponent Elkies28.K28Q071.datum020.exponent
    Elkies28.K28Q071.datum018.root Elkies28.K28Q071.datum019.root Elkies28.K28Q071.datum020.root
    45835 45836 45837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum018 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum018 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum019 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum019 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum020 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum020 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141300) =
      [(45835, 2), (45836, 2), (45837, 2)])

/-- Fully split scalar CSR row 141301, above 558473. -/
theorem row_141301 : ordinaryPi (FullData.A.row (141301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 558473) := ⟨Elkies28.K28Q071.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141301 : Fin 149155) 558473
    Elkies28.K28Q071.datum022.translatedRoot Elkies28.K28Q071.datum023.translatedRoot Elkies28.K28Q071.datum024.translatedRoot
    Elkies28.K28Q071.datum022.exponent Elkies28.K28Q071.datum023.exponent Elkies28.K28Q071.datum024.exponent
    Elkies28.K28Q071.datum022.root Elkies28.K28Q071.datum023.root Elkies28.K28Q071.datum024.root
    45839 45840 45841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum022 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum022 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum023 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum023 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum024 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum024 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141301) =
      [(45839, 2), (45840, 2), (45841, 2)])

/-- Fully split scalar CSR row 141302, above 558541. -/
theorem row_141302 : ordinaryPi (FullData.A.row (141302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 558541) := ⟨Elkies28.K28Q071.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141302 : Fin 149155) 558541
    Elkies28.K28Q071.datum032.translatedRoot Elkies28.K28Q071.datum033.translatedRoot Elkies28.K28Q071.datum034.translatedRoot
    Elkies28.K28Q071.datum032.exponent Elkies28.K28Q071.datum033.exponent Elkies28.K28Q071.datum034.exponent
    Elkies28.K28Q071.datum032.root Elkies28.K28Q071.datum033.root Elkies28.K28Q071.datum034.root
    45849 45850 45851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum032 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum032 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum032 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum033 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum033 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum034 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum034 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141302) =
      [(45849, 2), (45850, 2), (45851, 2)])

/-- Fully split scalar CSR row 141303, above 558931. -/
theorem row_141303 : ordinaryPi (FullData.A.row (141303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 558931) := ⟨Elkies28.K28Q071.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141303 : Fin 149155) 558931
    Elkies28.K28Q071.datum055.translatedRoot Elkies28.K28Q071.datum056.translatedRoot Elkies28.K28Q071.datum057.translatedRoot
    Elkies28.K28Q071.datum055.exponent Elkies28.K28Q071.datum056.exponent Elkies28.K28Q071.datum057.exponent
    Elkies28.K28Q071.datum055.root Elkies28.K28Q071.datum056.root Elkies28.K28Q071.datum057.root
    45872 45873 45874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum055 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum055 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum056 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum056 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum057 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum057 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141303) =
      [(45872, 2), (45873, 2), (45874, 2)])

/-- Fully split scalar CSR row 141304, above 558947. -/
theorem row_141304 : ordinaryPi (FullData.A.row (141304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 558947) := ⟨Elkies28.K28Q071.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141304 : Fin 149155) 558947
    Elkies28.K28Q071.datum058.translatedRoot Elkies28.K28Q071.datum059.translatedRoot Elkies28.K28Q071.datum060.translatedRoot
    Elkies28.K28Q071.datum058.exponent Elkies28.K28Q071.datum059.exponent Elkies28.K28Q071.datum060.exponent
    Elkies28.K28Q071.datum058.root Elkies28.K28Q071.datum059.root Elkies28.K28Q071.datum060.root
    45875 45876 45877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum058 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum058 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum059 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum059 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum059 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum060 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum060 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141304) =
      [(45875, 2), (45876, 2), (45877, 2)])

/-- Fully split scalar CSR row 141305, above 559049. -/
theorem row_141305 : ordinaryPi (FullData.A.row (141305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559049) := ⟨Elkies28.K28Q071.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141305 : Fin 149155) 559049
    Elkies28.K28Q071.datum062.translatedRoot Elkies28.K28Q071.datum063.translatedRoot Elkies28.K28Q071.datum064.translatedRoot
    Elkies28.K28Q071.datum062.exponent Elkies28.K28Q071.datum063.exponent Elkies28.K28Q071.datum064.exponent
    Elkies28.K28Q071.datum062.root Elkies28.K28Q071.datum063.root Elkies28.K28Q071.datum064.root
    45879 45880 45881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum062 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum062 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum062 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum063 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum063 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum064 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum064 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141305) =
      [(45879, 2), (45880, 2), (45881, 2)])

/-- Fully split scalar CSR row 141306, above 559123. -/
theorem row_141306 : ordinaryPi (FullData.A.row (141306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559123) := ⟨Elkies28.K28Q071.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141306 : Fin 149155) 559123
    Elkies28.K28Q071.datum069.translatedRoot Elkies28.K28Q071.datum070.translatedRoot Elkies28.K28Q071.datum071.translatedRoot
    Elkies28.K28Q071.datum069.exponent Elkies28.K28Q071.datum070.exponent Elkies28.K28Q071.datum071.exponent
    Elkies28.K28Q071.datum069.root Elkies28.K28Q071.datum070.root Elkies28.K28Q071.datum071.root
    45886 45887 45888
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum069 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum069 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum070 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum070 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum071 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum071 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45888, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141306) =
      [(45886, 2), (45887, 2), (45888, 2)])

/-- Fully split scalar CSR row 141307, above 559157. -/
theorem row_141307 : ordinaryPi (FullData.A.row (141307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559157) := ⟨Elkies28.K28Q071.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141307 : Fin 149155) 559157
    Elkies28.K28Q071.datum073.translatedRoot Elkies28.K28Q071.datum074.translatedRoot Elkies28.K28Q071.datum075.translatedRoot
    Elkies28.K28Q071.datum073.exponent Elkies28.K28Q071.datum074.exponent Elkies28.K28Q071.datum075.exponent
    Elkies28.K28Q071.datum073.root Elkies28.K28Q071.datum074.root Elkies28.K28Q071.datum075.root
    45890 45891 45892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum073 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum073 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum074 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum074 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum075 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum075 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141307) =
      [(45890, 2), (45891, 2), (45892, 2)])

/-- Fully split scalar CSR row 141308, above 559183. -/
theorem row_141308 : ordinaryPi (FullData.A.row (141308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559183) := ⟨Elkies28.K28Q071.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141308 : Fin 149155) 559183
    Elkies28.K28Q071.datum077.translatedRoot Elkies28.K28Q071.datum078.translatedRoot Elkies28.K28Q071.datum079.translatedRoot
    Elkies28.K28Q071.datum077.exponent Elkies28.K28Q071.datum078.exponent Elkies28.K28Q071.datum079.exponent
    Elkies28.K28Q071.datum077.root Elkies28.K28Q071.datum078.root Elkies28.K28Q071.datum079.root
    45894 45895 45896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum077 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum077 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum078 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum078 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum079 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum079 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum079 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141308) =
      [(45894, 2), (45895, 2), (45896, 2)])

/-- Fully split scalar CSR row 141309, above 559211. -/
theorem row_141309 : ordinaryPi (FullData.A.row (141309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559211) := ⟨Elkies28.K28Q071.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141309 : Fin 149155) 559211
    Elkies28.K28Q071.datum080.translatedRoot Elkies28.K28Q071.datum081.translatedRoot Elkies28.K28Q071.datum082.translatedRoot
    Elkies28.K28Q071.datum080.exponent Elkies28.K28Q071.datum081.exponent Elkies28.K28Q071.datum082.exponent
    Elkies28.K28Q071.datum080.root Elkies28.K28Q071.datum081.root Elkies28.K28Q071.datum082.root
    45897 45898 45899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum080 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum080 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum080 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum081 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum081 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum081 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum082 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum082 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141309) =
      [(45897, 2), (45898, 2), (45899, 2)])

/-- Fully split scalar CSR row 141310, above 559319. -/
theorem row_141310 : ordinaryPi (FullData.A.row (141310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559319) := ⟨Elkies28.K28Q071.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141310 : Fin 149155) 559319
    Elkies28.K28Q071.datum089.translatedRoot Elkies28.K28Q071.datum090.translatedRoot Elkies28.K28Q071.datum091.translatedRoot
    Elkies28.K28Q071.datum089.exponent Elkies28.K28Q071.datum090.exponent Elkies28.K28Q071.datum091.exponent
    Elkies28.K28Q071.datum089.root Elkies28.K28Q071.datum090.root Elkies28.K28Q071.datum091.root
    45906 45907 45908
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum089 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum089 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum090 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum090 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum090 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum091 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum091 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45908, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141310) =
      [(45906, 2), (45907, 2), (45908, 2)])

/-- Fully split scalar CSR row 141311, above 559421. -/
theorem row_141311 : ordinaryPi (FullData.A.row (141311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559421) := ⟨Elkies28.K28Q071.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141311 : Fin 149155) 559421
    Elkies28.K28Q071.datum097.translatedRoot Elkies28.K28Q071.datum098.translatedRoot Elkies28.K28Q071.datum099.translatedRoot
    Elkies28.K28Q071.datum097.exponent Elkies28.K28Q071.datum098.exponent Elkies28.K28Q071.datum099.exponent
    Elkies28.K28Q071.datum097.root Elkies28.K28Q071.datum098.root Elkies28.K28Q071.datum099.root
    45914 45915 45916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum097 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum097 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum098 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum098 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum099 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum099 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141311) =
      [(45914, 2), (45915, 2), (45916, 2)])

/-- Fully split scalar CSR row 141312, above 559541. -/
theorem row_141312 : ordinaryPi (FullData.A.row (141312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559541) := ⟨Elkies28.K28Q071.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141312 : Fin 149155) 559541
    Elkies28.K28Q071.datum104.translatedRoot Elkies28.K28Q071.datum105.translatedRoot Elkies28.K28Q071.datum106.translatedRoot
    Elkies28.K28Q071.datum104.exponent Elkies28.K28Q071.datum105.exponent Elkies28.K28Q071.datum106.exponent
    Elkies28.K28Q071.datum104.root Elkies28.K28Q071.datum105.root Elkies28.K28Q071.datum106.root
    45921 45922 45923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum104 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum104 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum104 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum105 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum105 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum106 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum106 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141312) =
      [(45921, 2), (45922, 2), (45923, 2)])

/-- Fully split scalar CSR row 141313, above 559547. -/
theorem row_141313 : ordinaryPi (FullData.A.row (141313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559547) := ⟨Elkies28.K28Q071.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141313 : Fin 149155) 559547
    Elkies28.K28Q071.datum107.translatedRoot Elkies28.K28Q071.datum108.translatedRoot Elkies28.K28Q071.datum109.translatedRoot
    Elkies28.K28Q071.datum107.exponent Elkies28.K28Q071.datum108.exponent Elkies28.K28Q071.datum109.exponent
    Elkies28.K28Q071.datum107.root Elkies28.K28Q071.datum108.root Elkies28.K28Q071.datum109.root
    45924 45925 45926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum107 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum107 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum108 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum108 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum109 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum109 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum109 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141313) =
      [(45924, 2), (45925, 2), (45926, 2)])

/-- Fully split scalar CSR row 141314, above 559709. -/
theorem row_141314 : ordinaryPi (FullData.A.row (141314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559709) := ⟨Elkies28.K28Q071.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141314 : Fin 149155) 559709
    Elkies28.K28Q071.datum117.translatedRoot Elkies28.K28Q071.datum118.translatedRoot Elkies28.K28Q071.datum119.translatedRoot
    Elkies28.K28Q071.datum117.exponent Elkies28.K28Q071.datum118.exponent Elkies28.K28Q071.datum119.exponent
    Elkies28.K28Q071.datum117.root Elkies28.K28Q071.datum118.root Elkies28.K28Q071.datum119.root
    45934 45935 45936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum117 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum117 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum118 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum118 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum119 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum119 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141314) =
      [(45934, 2), (45935, 2), (45936, 2)])

/-- Fully split scalar CSR row 141315, above 559739. -/
theorem row_141315 : ordinaryPi (FullData.A.row (141315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559739) := ⟨Elkies28.K28Q071.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141315 : Fin 149155) 559739
    Elkies28.K28Q071.datum120.translatedRoot Elkies28.K28Q071.datum121.translatedRoot Elkies28.K28Q071.datum122.translatedRoot
    Elkies28.K28Q071.datum120.exponent Elkies28.K28Q071.datum121.exponent Elkies28.K28Q071.datum122.exponent
    Elkies28.K28Q071.datum120.root Elkies28.K28Q071.datum121.root Elkies28.K28Q071.datum122.root
    45937 45938 45939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum120 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum120 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum121 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum121 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum122 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum122 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum122 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141315) =
      [(45937, 2), (45938, 2), (45939, 2)])

/-- Fully split scalar CSR row 141316, above 559747. -/
theorem row_141316 : ordinaryPi (FullData.A.row (141316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559747) := ⟨Elkies28.K28Q071.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141316 : Fin 149155) 559747
    Elkies28.K28Q071.datum123.translatedRoot Elkies28.K28Q071.datum124.translatedRoot Elkies28.K28Q071.datum125.translatedRoot
    Elkies28.K28Q071.datum123.exponent Elkies28.K28Q071.datum124.exponent Elkies28.K28Q071.datum125.exponent
    Elkies28.K28Q071.datum123.root Elkies28.K28Q071.datum124.root Elkies28.K28Q071.datum125.root
    45940 45941 45942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum123 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum123 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum123 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum124 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum124 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum124 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum125 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum125 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141316) =
      [(45940, 2), (45941, 2), (45942, 2)])

/-- Fully split scalar CSR row 141317, above 559813. -/
theorem row_141317 : ordinaryPi (FullData.A.row (141317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559813) := ⟨Elkies28.K28Q071.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141317 : Fin 149155) 559813
    Elkies28.K28Q071.datum129.translatedRoot Elkies28.K28Q071.datum130.translatedRoot Elkies28.K28Q071.datum131.translatedRoot
    Elkies28.K28Q071.datum129.exponent Elkies28.K28Q071.datum130.exponent Elkies28.K28Q071.datum131.exponent
    Elkies28.K28Q071.datum129.root Elkies28.K28Q071.datum130.root Elkies28.K28Q071.datum131.root
    45946 45947 45948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum129 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum129 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum130 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum130 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum131 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum131 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141317) =
      [(45946, 2), (45947, 2), (45948, 2)])

/-- Fully split scalar CSR row 141318, above 559859. -/
theorem row_141318 : ordinaryPi (FullData.A.row (141318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 559859) := ⟨Elkies28.K28Q071.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141318 : Fin 149155) 559859
    Elkies28.K28Q071.datum134.translatedRoot Elkies28.K28Q071.datum135.translatedRoot Elkies28.K28Q071.datum136.translatedRoot
    Elkies28.K28Q071.datum134.exponent Elkies28.K28Q071.datum135.exponent Elkies28.K28Q071.datum136.exponent
    Elkies28.K28Q071.datum134.root Elkies28.K28Q071.datum135.root Elkies28.K28Q071.datum136.root
    45951 45952 45953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum134 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum134 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum135 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum135 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum136 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum136 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141318) =
      [(45951, 2), (45952, 2), (45953, 2)])

/-- Fully split scalar CSR row 141319, above 560093. -/
theorem row_141319 : ordinaryPi (FullData.A.row (141319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560093) := ⟨Elkies28.K28Q071.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141319 : Fin 149155) 560093
    Elkies28.K28Q071.datum147.translatedRoot Elkies28.K28Q071.datum148.translatedRoot Elkies28.K28Q071.datum149.translatedRoot
    Elkies28.K28Q071.datum147.exponent Elkies28.K28Q071.datum148.exponent Elkies28.K28Q071.datum149.exponent
    Elkies28.K28Q071.datum147.root Elkies28.K28Q071.datum148.root Elkies28.K28Q071.datum149.root
    45964 45965 45966
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum147 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum147 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum148 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum148 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum149 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum149 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45966, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141319) =
      [(45964, 2), (45965, 2), (45966, 2)])

/-- Fully split scalar CSR row 141320, above 560171. -/
theorem row_141320 : ordinaryPi (FullData.A.row (141320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560171) := ⟨Elkies28.K28Q071.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141320 : Fin 149155) 560171
    Elkies28.K28Q071.datum155.translatedRoot Elkies28.K28Q071.datum156.translatedRoot Elkies28.K28Q071.datum157.translatedRoot
    Elkies28.K28Q071.datum155.exponent Elkies28.K28Q071.datum156.exponent Elkies28.K28Q071.datum157.exponent
    Elkies28.K28Q071.datum155.root Elkies28.K28Q071.datum156.root Elkies28.K28Q071.datum157.root
    45972 45973 45974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum155 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum155 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum156 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum156 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum157 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum157 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum157 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141320) =
      [(45972, 2), (45973, 2), (45974, 2)])

/-- Fully split scalar CSR row 141321, above 560239. -/
theorem row_141321 : ordinaryPi (FullData.A.row (141321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560239) := ⟨Elkies28.K28Q071.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141321 : Fin 149155) 560239
    Elkies28.K28Q071.datum164.translatedRoot Elkies28.K28Q071.datum165.translatedRoot Elkies28.K28Q071.datum166.translatedRoot
    Elkies28.K28Q071.datum164.exponent Elkies28.K28Q071.datum165.exponent Elkies28.K28Q071.datum166.exponent
    Elkies28.K28Q071.datum164.root Elkies28.K28Q071.datum165.root Elkies28.K28Q071.datum166.root
    45981 45982 45983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum164 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum164 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum164 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum165 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum165 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum166 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum166 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum166 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141321) =
      [(45981, 2), (45982, 2), (45983, 2)])

/-- Fully split scalar CSR row 141322, above 560297. -/
theorem row_141322 : ordinaryPi (FullData.A.row (141322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560297) := ⟨Elkies28.K28Q071.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141322 : Fin 149155) 560297
    Elkies28.K28Q071.datum170.translatedRoot Elkies28.K28Q071.datum171.translatedRoot Elkies28.K28Q071.datum172.translatedRoot
    Elkies28.K28Q071.datum170.exponent Elkies28.K28Q071.datum171.exponent Elkies28.K28Q071.datum172.exponent
    Elkies28.K28Q071.datum170.root Elkies28.K28Q071.datum171.root Elkies28.K28Q071.datum172.root
    45987 45988 45989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum170 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum170 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum171 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum171 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum171 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum172 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum172 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum172 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141322) =
      [(45987, 2), (45988, 2), (45989, 2)])

/-- Fully split scalar CSR row 141323, above 560299. -/
theorem row_141323 : ordinaryPi (FullData.A.row (141323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560299) := ⟨Elkies28.K28Q071.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141323 : Fin 149155) 560299
    Elkies28.K28Q071.datum173.translatedRoot Elkies28.K28Q071.datum174.translatedRoot Elkies28.K28Q071.datum175.translatedRoot
    Elkies28.K28Q071.datum173.exponent Elkies28.K28Q071.datum174.exponent Elkies28.K28Q071.datum175.exponent
    Elkies28.K28Q071.datum173.root Elkies28.K28Q071.datum174.root Elkies28.K28Q071.datum175.root
    45990 45991 45992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum173 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum173 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum173 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum174 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum174 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum175 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum175 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141323) =
      [(45990, 2), (45991, 2), (45992, 2)])

/-- Fully split scalar CSR row 141324, above 560341. -/
theorem row_141324 : ordinaryPi (FullData.A.row (141324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560341) := ⟨Elkies28.K28Q071.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141324 : Fin 149155) 560341
    Elkies28.K28Q071.datum178.translatedRoot Elkies28.K28Q071.datum179.translatedRoot Elkies28.K28Q071.datum180.translatedRoot
    Elkies28.K28Q071.datum178.exponent Elkies28.K28Q071.datum179.exponent Elkies28.K28Q071.datum180.exponent
    Elkies28.K28Q071.datum178.root Elkies28.K28Q071.datum179.root Elkies28.K28Q071.datum180.root
    45995 45996 45997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum178 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum178 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum179 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum179 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum180 ∈ Elkies28.K28C229.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum180 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141324) =
      [(45995, 2), (45996, 2), (45997, 2)])

/-- Fully split scalar CSR row 141325, above 560491. -/
theorem row_141325 : ordinaryPi (FullData.A.row (141325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560491) := ⟨Elkies28.K28Q071.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141325 : Fin 149155) 560491
    Elkies28.K28Q071.datum186.translatedRoot Elkies28.K28Q071.datum187.translatedRoot Elkies28.K28Q071.datum188.translatedRoot
    Elkies28.K28Q071.datum186.exponent Elkies28.K28Q071.datum187.exponent Elkies28.K28Q071.datum188.exponent
    Elkies28.K28Q071.datum186.root Elkies28.K28Q071.datum187.root Elkies28.K28Q071.datum188.root
    46003 46004 46005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum186 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum186 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum187 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum187 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum188 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum188 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141325) =
      [(46003, 2), (46004, 2), (46005, 2)])

/-- Fully split scalar CSR row 141326, above 560503. -/
theorem row_141326 : ordinaryPi (FullData.A.row (141326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560503) := ⟨Elkies28.K28Q071.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141326 : Fin 149155) 560503
    Elkies28.K28Q071.datum189.translatedRoot Elkies28.K28Q071.datum190.translatedRoot Elkies28.K28Q071.datum191.translatedRoot
    Elkies28.K28Q071.datum189.exponent Elkies28.K28Q071.datum190.exponent Elkies28.K28Q071.datum191.exponent
    Elkies28.K28Q071.datum189.root Elkies28.K28Q071.datum190.root Elkies28.K28Q071.datum191.root
    46006 46007 46008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum189 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum189 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum190 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum190 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum191 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum191 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141326) =
      [(46006, 2), (46007, 2), (46008, 2)])

/-- Fully split scalar CSR row 141327, above 560701. -/
theorem row_141327 : ordinaryPi (FullData.A.row (141327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560701) := ⟨Elkies28.K28Q071.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141327 : Fin 149155) 560701
    Elkies28.K28Q071.datum202.translatedRoot Elkies28.K28Q071.datum203.translatedRoot Elkies28.K28Q071.datum204.translatedRoot
    Elkies28.K28Q071.datum202.exponent Elkies28.K28Q071.datum203.exponent Elkies28.K28Q071.datum204.exponent
    Elkies28.K28Q071.datum202.root Elkies28.K28Q071.datum203.root Elkies28.K28Q071.datum204.root
    46019 46020 46021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum202 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum202 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum203 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum203 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum204 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum204 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141327) =
      [(46019, 2), (46020, 2), (46021, 2)])

/-- Fully split scalar CSR row 141328, above 560767. -/
theorem row_141328 : ordinaryPi (FullData.A.row (141328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560767) := ⟨Elkies28.K28Q071.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141328 : Fin 149155) 560767
    Elkies28.K28Q071.datum207.translatedRoot Elkies28.K28Q071.datum208.translatedRoot Elkies28.K28Q071.datum209.translatedRoot
    Elkies28.K28Q071.datum207.exponent Elkies28.K28Q071.datum208.exponent Elkies28.K28Q071.datum209.exponent
    Elkies28.K28Q071.datum207.root Elkies28.K28Q071.datum208.root Elkies28.K28Q071.datum209.root
    46024 46025 46026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum207 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum207 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum208 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum208 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum209 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum209 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141328) =
      [(46024, 2), (46025, 2), (46026, 2)])

/-- Fully split scalar CSR row 141329, above 560869. -/
theorem row_141329 : ordinaryPi (FullData.A.row (141329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560869) := ⟨Elkies28.K28Q071.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141329 : Fin 149155) 560869
    Elkies28.K28Q071.datum214.translatedRoot Elkies28.K28Q071.datum215.translatedRoot Elkies28.K28Q071.datum216.translatedRoot
    Elkies28.K28Q071.datum214.exponent Elkies28.K28Q071.datum215.exponent Elkies28.K28Q071.datum216.exponent
    Elkies28.K28Q071.datum214.root Elkies28.K28Q071.datum215.root Elkies28.K28Q071.datum216.root
    46031 46032 46033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum214 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum214 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum215 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum215 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum216 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum216 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141329) =
      [(46031, 2), (46032, 2), (46033, 2)])

/-- Fully split scalar CSR row 141330, above 560887. -/
theorem row_141330 : ordinaryPi (FullData.A.row (141330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560887) := ⟨Elkies28.K28Q071.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141330 : Fin 149155) 560887
    Elkies28.K28Q071.datum217.translatedRoot Elkies28.K28Q071.datum218.translatedRoot Elkies28.K28Q071.datum219.translatedRoot
    Elkies28.K28Q071.datum217.exponent Elkies28.K28Q071.datum218.exponent Elkies28.K28Q071.datum219.exponent
    Elkies28.K28Q071.datum217.root Elkies28.K28Q071.datum218.root Elkies28.K28Q071.datum219.root
    46034 46035 46036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum217 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum217 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum218 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum218 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum219 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum219 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141330) =
      [(46034, 2), (46035, 2), (46036, 2)])

/-- Fully split scalar CSR row 141331, above 560893. -/
theorem row_141331 : ordinaryPi (FullData.A.row (141331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560893) := ⟨Elkies28.K28Q071.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141331 : Fin 149155) 560893
    Elkies28.K28Q071.datum221.translatedRoot Elkies28.K28Q071.datum222.translatedRoot Elkies28.K28Q071.datum223.translatedRoot
    Elkies28.K28Q071.datum221.exponent Elkies28.K28Q071.datum222.exponent Elkies28.K28Q071.datum223.exponent
    Elkies28.K28Q071.datum221.root Elkies28.K28Q071.datum222.root Elkies28.K28Q071.datum223.root
    46038 46039 46040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum221 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum221 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum222 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum222 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum222 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum223 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum223 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum223 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141331) =
      [(46038, 2), (46039, 2), (46040, 2)])

/-- Fully split scalar CSR row 141332, above 560941. -/
theorem row_141332 : ordinaryPi (FullData.A.row (141332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 560941) := ⟨Elkies28.K28Q071.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141332 : Fin 149155) 560941
    Elkies28.K28Q071.datum226.translatedRoot Elkies28.K28Q071.datum227.translatedRoot Elkies28.K28Q071.datum228.translatedRoot
    Elkies28.K28Q071.datum226.exponent Elkies28.K28Q071.datum227.exponent Elkies28.K28Q071.datum228.exponent
    Elkies28.K28Q071.datum226.root Elkies28.K28Q071.datum227.root Elkies28.K28Q071.datum228.root
    46043 46044 46045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum226 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum226 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum227 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum227 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum227 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum228 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum228 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141332) =
      [(46043, 2), (46044, 2), (46045, 2)])

/-- Fully split scalar CSR row 141333, above 561047. -/
theorem row_141333 : ordinaryPi (FullData.A.row (141333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561047) := ⟨Elkies28.K28Q071.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141333 : Fin 149155) 561047
    Elkies28.K28Q071.datum231.translatedRoot Elkies28.K28Q071.datum232.translatedRoot Elkies28.K28Q071.datum233.translatedRoot
    Elkies28.K28Q071.datum231.exponent Elkies28.K28Q071.datum232.exponent Elkies28.K28Q071.datum233.exponent
    Elkies28.K28Q071.datum231.root Elkies28.K28Q071.datum232.root Elkies28.K28Q071.datum233.root
    46048 46049 46050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum231 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum231 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum231 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum232 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum232 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum233 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum233 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum233 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141333) =
      [(46048, 2), (46049, 2), (46050, 2)])

/-- Fully split scalar CSR row 141334, above 561229. -/
theorem row_141334 : ordinaryPi (FullData.A.row (141334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561229) := ⟨Elkies28.K28Q071.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141334 : Fin 149155) 561229
    Elkies28.K28Q071.datum245.translatedRoot Elkies28.K28Q071.datum246.translatedRoot Elkies28.K28Q071.datum247.translatedRoot
    Elkies28.K28Q071.datum245.exponent Elkies28.K28Q071.datum246.exponent Elkies28.K28Q071.datum247.exponent
    Elkies28.K28Q071.datum245.root Elkies28.K28Q071.datum246.root Elkies28.K28Q071.datum247.root
    46062 46063 46064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum245 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum245 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum246 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum246 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum247 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum247 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141334) =
      [(46062, 2), (46063, 2), (46064, 2)])

/-- Fully split scalar CSR row 141335, above 561307. -/
theorem row_141335 : ordinaryPi (FullData.A.row (141335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561307) := ⟨Elkies28.K28Q071.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141335 : Fin 149155) 561307
    Elkies28.K28Q071.datum250.translatedRoot Elkies28.K28Q071.datum251.translatedRoot Elkies28.K28Q071.datum252.translatedRoot
    Elkies28.K28Q071.datum250.exponent Elkies28.K28Q071.datum251.exponent Elkies28.K28Q071.datum252.exponent
    Elkies28.K28Q071.datum250.root Elkies28.K28Q071.datum251.root Elkies28.K28Q071.datum252.root
    46067 46068 46069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum250 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum250 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum251 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum251 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum251 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum252 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum252 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum252 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141335) =
      [(46067, 2), (46068, 2), (46069, 2)])

/-- Fully split scalar CSR row 141336, above 561343. -/
theorem row_141336 : ordinaryPi (FullData.A.row (141336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561343) := ⟨Elkies28.K28Q071.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141336 : Fin 149155) 561343
    Elkies28.K28Q071.datum254.translatedRoot Elkies28.K28Q071.datum255.translatedRoot Elkies28.K28Q071.datum256.translatedRoot
    Elkies28.K28Q071.datum254.exponent Elkies28.K28Q071.datum255.exponent Elkies28.K28Q071.datum256.exponent
    Elkies28.K28Q071.datum254.root Elkies28.K28Q071.datum255.root Elkies28.K28Q071.datum256.root
    46071 46072 46073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum254 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum254 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum255 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum255 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum256 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum256 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141336) =
      [(46071, 2), (46072, 2), (46073, 2)])

/-- Fully split scalar CSR row 141337, above 561347. -/
theorem row_141337 : ordinaryPi (FullData.A.row (141337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561347) := ⟨Elkies28.K28Q071.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141337 : Fin 149155) 561347
    Elkies28.K28Q071.datum257.translatedRoot Elkies28.K28Q071.datum258.translatedRoot Elkies28.K28Q071.datum259.translatedRoot
    Elkies28.K28Q071.datum257.exponent Elkies28.K28Q071.datum258.exponent Elkies28.K28Q071.datum259.exponent
    Elkies28.K28Q071.datum257.root Elkies28.K28Q071.datum258.root Elkies28.K28Q071.datum259.root
    46074 46075 46076
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum257 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum257 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum258 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum258 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum259 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum259 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46076, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141337) =
      [(46074, 2), (46075, 2), (46076, 2)])

/-- Fully split scalar CSR row 141338, above 561373. -/
theorem row_141338 : ordinaryPi (FullData.A.row (141338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561373) := ⟨Elkies28.K28Q071.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141338 : Fin 149155) 561373
    Elkies28.K28Q071.datum260.translatedRoot Elkies28.K28Q071.datum261.translatedRoot Elkies28.K28Q071.datum262.translatedRoot
    Elkies28.K28Q071.datum260.exponent Elkies28.K28Q071.datum261.exponent Elkies28.K28Q071.datum262.exponent
    Elkies28.K28Q071.datum260.root Elkies28.K28Q071.datum261.root Elkies28.K28Q071.datum262.root
    46077 46078 46079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum260 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum260 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum260 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum261 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum261 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum262 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum262 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141338) =
      [(46077, 2), (46078, 2), (46079, 2)])

/-- Fully split scalar CSR row 141339, above 561389. -/
theorem row_141339 : ordinaryPi (FullData.A.row (141339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561389) := ⟨Elkies28.K28Q071.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141339 : Fin 149155) 561389
    Elkies28.K28Q071.datum264.translatedRoot Elkies28.K28Q071.datum265.translatedRoot Elkies28.K28Q071.datum266.translatedRoot
    Elkies28.K28Q071.datum264.exponent Elkies28.K28Q071.datum265.exponent Elkies28.K28Q071.datum266.exponent
    Elkies28.K28Q071.datum264.root Elkies28.K28Q071.datum265.root Elkies28.K28Q071.datum266.root
    46081 46082 46083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum264 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum264 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum265 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum265 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum265 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum266 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum266 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141339) =
      [(46081, 2), (46082, 2), (46083, 2)])

/-- Fully split scalar CSR row 141340, above 561409. -/
theorem row_141340 : ordinaryPi (FullData.A.row (141340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561409) := ⟨Elkies28.K28Q071.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141340 : Fin 149155) 561409
    Elkies28.K28Q071.datum267.translatedRoot Elkies28.K28Q071.datum268.translatedRoot Elkies28.K28Q071.datum269.translatedRoot
    Elkies28.K28Q071.datum267.exponent Elkies28.K28Q071.datum268.exponent Elkies28.K28Q071.datum269.exponent
    Elkies28.K28Q071.datum267.root Elkies28.K28Q071.datum268.root Elkies28.K28Q071.datum269.root
    46084 46085 46086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum267 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum267 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum267 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum268 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum268 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum269 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum269 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141340) =
      [(46084, 2), (46085, 2), (46086, 2)])

/-- Fully split scalar CSR row 141341, above 561529. -/
theorem row_141341 : ordinaryPi (FullData.A.row (141341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561529) := ⟨Elkies28.K28Q071.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141341 : Fin 149155) 561529
    Elkies28.K28Q071.datum272.translatedRoot Elkies28.K28Q071.datum273.translatedRoot Elkies28.K28Q071.datum274.translatedRoot
    Elkies28.K28Q071.datum272.exponent Elkies28.K28Q071.datum273.exponent Elkies28.K28Q071.datum274.exponent
    Elkies28.K28Q071.datum272.root Elkies28.K28Q071.datum273.root Elkies28.K28Q071.datum274.root
    46089 46090 46091
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum272 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum272 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum272 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum273 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum273 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum274 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum274 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46091, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141341) =
      [(46089, 2), (46090, 2), (46091, 2)])

/-- Fully split scalar CSR row 141342, above 561787. -/
theorem row_141342 : ordinaryPi (FullData.A.row (141342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561787) := ⟨Elkies28.K28Q071.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141342 : Fin 149155) 561787
    Elkies28.K28Q071.datum281.translatedRoot Elkies28.K28Q071.datum282.translatedRoot Elkies28.K28Q071.datum283.translatedRoot
    Elkies28.K28Q071.datum281.exponent Elkies28.K28Q071.datum282.exponent Elkies28.K28Q071.datum283.exponent
    Elkies28.K28Q071.datum281.root Elkies28.K28Q071.datum282.root Elkies28.K28Q071.datum283.root
    46098 46099 46100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum281 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum281 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum281 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum282 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum282 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum282 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum283 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum283 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141342) =
      [(46098, 2), (46099, 2), (46100, 2)])

/-- Fully split scalar CSR row 141343, above 561797. -/
theorem row_141343 : ordinaryPi (FullData.A.row (141343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561797) := ⟨Elkies28.K28Q071.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141343 : Fin 149155) 561797
    Elkies28.K28Q071.datum284.translatedRoot Elkies28.K28Q071.datum285.translatedRoot Elkies28.K28Q071.datum286.translatedRoot
    Elkies28.K28Q071.datum284.exponent Elkies28.K28Q071.datum285.exponent Elkies28.K28Q071.datum286.exponent
    Elkies28.K28Q071.datum284.root Elkies28.K28Q071.datum285.root Elkies28.K28Q071.datum286.root
    46101 46102 46103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum284 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum284 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum285 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum285 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum286 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum286 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141343) =
      [(46101, 2), (46102, 2), (46103, 2)])

/-- Fully split scalar CSR row 141344, above 561973. -/
theorem row_141344 : ordinaryPi (FullData.A.row (141344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561973) := ⟨Elkies28.K28Q071.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141344 : Fin 149155) 561973
    Elkies28.K28Q071.datum293.translatedRoot Elkies28.K28Q071.datum294.translatedRoot Elkies28.K28Q071.datum295.translatedRoot
    Elkies28.K28Q071.datum293.exponent Elkies28.K28Q071.datum294.exponent Elkies28.K28Q071.datum295.exponent
    Elkies28.K28Q071.datum293.root Elkies28.K28Q071.datum294.root Elkies28.K28Q071.datum295.root
    46110 46111 46112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum293 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum293 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum294 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum294 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum295 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum295 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum295 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141344) =
      [(46110, 2), (46111, 2), (46112, 2)])

/-- Fully split scalar CSR row 141345, above 561983. -/
theorem row_141345 : ordinaryPi (FullData.A.row (141345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 561983) := ⟨Elkies28.K28Q071.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141345 : Fin 149155) 561983
    Elkies28.K28Q071.datum296.translatedRoot Elkies28.K28Q071.datum297.translatedRoot Elkies28.K28Q071.datum298.translatedRoot
    Elkies28.K28Q071.datum296.exponent Elkies28.K28Q071.datum297.exponent Elkies28.K28Q071.datum298.exponent
    Elkies28.K28Q071.datum296.root Elkies28.K28Q071.datum297.root Elkies28.K28Q071.datum298.root
    46113 46114 46115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum296 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum296 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum296 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum297 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum297 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum297 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum298 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum298 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141345) =
      [(46113, 2), (46114, 2), (46115, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
