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
/-- Fully split scalar CSR row 134245, above 34807. -/
theorem row_134245 : ordinaryPi (FullData.A.row (134245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34807) := ⟨Elkies28.K28R018.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134245 : Fin 149155) 34807
    Elkies28.K28R018.datum055.translatedRoot Elkies28.K28R018.datum056.translatedRoot Elkies28.K28R018.datum057.translatedRoot
    Elkies28.K28R018.datum055.exponent Elkies28.K28R018.datum056.exponent Elkies28.K28R018.datum057.exponent
    Elkies28.K28R018.datum055.root Elkies28.K28R018.datum056.root Elkies28.K28R018.datum057.root
    3670 3671 3672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum055 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum055 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum056 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum056 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum057 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum057 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134245) =
      [(3670, 2), (3671, 2), (3672, 2)])

/-- Fully split scalar CSR row 134246, above 34819. -/
theorem row_134246 : ordinaryPi (FullData.A.row (134246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34819) := ⟨Elkies28.K28R018.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134246 : Fin 149155) 34819
    Elkies28.K28R018.datum058.translatedRoot Elkies28.K28R018.datum059.translatedRoot Elkies28.K28R018.datum060.translatedRoot
    Elkies28.K28R018.datum058.exponent Elkies28.K28R018.datum059.exponent Elkies28.K28R018.datum060.exponent
    Elkies28.K28R018.datum058.root Elkies28.K28R018.datum059.root Elkies28.K28R018.datum060.root
    3673 3674 3675
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum058 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum058 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum059 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum059 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum060 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum060 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3675, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134246) =
      [(3673, 2), (3674, 2), (3675, 2)])

/-- Fully split scalar CSR row 134247, above 35053. -/
theorem row_134247 : ordinaryPi (FullData.A.row (134247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35053) := ⟨Elkies28.K28R018.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134247 : Fin 149155) 35053
    Elkies28.K28R018.datum071.translatedRoot Elkies28.K28R018.datum072.translatedRoot Elkies28.K28R018.datum073.translatedRoot
    Elkies28.K28R018.datum071.exponent Elkies28.K28R018.datum072.exponent Elkies28.K28R018.datum073.exponent
    Elkies28.K28R018.datum071.root Elkies28.K28R018.datum072.root Elkies28.K28R018.datum073.root
    3686 3687 3688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum071 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum071 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum072 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum072 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum073 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum073 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134247) =
      [(3686, 2), (3687, 2), (3688, 2)])

/-- Fully split scalar CSR row 134248, above 35081. -/
theorem row_134248 : ordinaryPi (FullData.A.row (134248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35081) := ⟨Elkies28.K28R018.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134248 : Fin 149155) 35081
    Elkies28.K28R018.datum075.translatedRoot Elkies28.K28R018.datum076.translatedRoot Elkies28.K28R018.datum077.translatedRoot
    Elkies28.K28R018.datum075.exponent Elkies28.K28R018.datum076.exponent Elkies28.K28R018.datum077.exponent
    Elkies28.K28R018.datum075.root Elkies28.K28R018.datum076.root Elkies28.K28R018.datum077.root
    3690 3691 3692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum075 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum075 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum076 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum076 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum077 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum077 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134248) =
      [(3690, 2), (3691, 2), (3692, 2)])

/-- Fully split scalar CSR row 134249, above 35129. -/
theorem row_134249 : ordinaryPi (FullData.A.row (134249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35129) := ⟨Elkies28.K28R018.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134249 : Fin 149155) 35129
    Elkies28.K28R018.datum082.translatedRoot Elkies28.K28R018.datum083.translatedRoot Elkies28.K28R018.datum084.translatedRoot
    Elkies28.K28R018.datum082.exponent Elkies28.K28R018.datum083.exponent Elkies28.K28R018.datum084.exponent
    Elkies28.K28R018.datum082.root Elkies28.K28R018.datum083.root Elkies28.K28R018.datum084.root
    3697 3698 3699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum082 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum082 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum083 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum083 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum084 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum084 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134249) =
      [(3697, 2), (3698, 2), (3699, 2)])

/-- Fully split scalar CSR row 134250, above 35149. -/
theorem row_134250 : ordinaryPi (FullData.A.row (134250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35149) := ⟨Elkies28.K28R018.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134250 : Fin 149155) 35149
    Elkies28.K28R018.datum086.translatedRoot Elkies28.K28R018.datum087.translatedRoot Elkies28.K28R018.datum088.translatedRoot
    Elkies28.K28R018.datum086.exponent Elkies28.K28R018.datum087.exponent Elkies28.K28R018.datum088.exponent
    Elkies28.K28R018.datum086.root Elkies28.K28R018.datum087.root Elkies28.K28R018.datum088.root
    3701 3702 3703
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum086 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum086 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum087 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum087 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum088 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum088 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3703, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134250) =
      [(3701, 2), (3702, 2), (3703, 2)])

/-- Fully split scalar CSR row 134251, above 35407. -/
theorem row_134251 : ordinaryPi (FullData.A.row (134251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35407) := ⟨Elkies28.K28R018.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134251 : Fin 149155) 35407
    Elkies28.K28R018.datum102.translatedRoot Elkies28.K28R018.datum103.translatedRoot Elkies28.K28R018.datum104.translatedRoot
    Elkies28.K28R018.datum102.exponent Elkies28.K28R018.datum103.exponent Elkies28.K28R018.datum104.exponent
    Elkies28.K28R018.datum102.root Elkies28.K28R018.datum103.root Elkies28.K28R018.datum104.root
    3717 3718 3719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum102 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum102 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum103 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum103 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum104 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum104 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134251) =
      [(3717, 2), (3718, 2), (3719, 2)])

/-- Fully split scalar CSR row 134252, above 35419. -/
theorem row_134252 : ordinaryPi (FullData.A.row (134252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35419) := ⟨Elkies28.K28R018.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134252 : Fin 149155) 35419
    Elkies28.K28R018.datum105.translatedRoot Elkies28.K28R018.datum106.translatedRoot Elkies28.K28R018.datum107.translatedRoot
    Elkies28.K28R018.datum105.exponent Elkies28.K28R018.datum106.exponent Elkies28.K28R018.datum107.exponent
    Elkies28.K28R018.datum105.root Elkies28.K28R018.datum106.root Elkies28.K28R018.datum107.root
    3720 3721 3722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum105 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum105 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum106 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum106 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum107 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum107 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134252) =
      [(3720, 2), (3721, 2), (3722, 2)])

/-- Fully split scalar CSR row 134253, above 35491. -/
theorem row_134253 : ordinaryPi (FullData.A.row (134253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35491) := ⟨Elkies28.K28R018.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134253 : Fin 149155) 35491
    Elkies28.K28R018.datum111.translatedRoot Elkies28.K28R018.datum112.translatedRoot Elkies28.K28R018.datum113.translatedRoot
    Elkies28.K28R018.datum111.exponent Elkies28.K28R018.datum112.exponent Elkies28.K28R018.datum113.exponent
    Elkies28.K28R018.datum111.root Elkies28.K28R018.datum112.root Elkies28.K28R018.datum113.root
    3726 3727 3728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum111 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum111 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum112 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum112 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum113 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum113 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134253) =
      [(3726, 2), (3727, 2), (3728, 2)])

/-- Fully split scalar CSR row 134254, above 35527. -/
theorem row_134254 : ordinaryPi (FullData.A.row (134254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35527) := ⟨Elkies28.K28R018.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134254 : Fin 149155) 35527
    Elkies28.K28R018.datum115.translatedRoot Elkies28.K28R018.datum116.translatedRoot Elkies28.K28R018.datum117.translatedRoot
    Elkies28.K28R018.datum115.exponent Elkies28.K28R018.datum116.exponent Elkies28.K28R018.datum117.exponent
    Elkies28.K28R018.datum115.root Elkies28.K28R018.datum116.root Elkies28.K28R018.datum117.root
    3730 3731 3732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum115 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum115 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum116 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum116 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum117 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum117 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134254) =
      [(3730, 2), (3731, 2), (3732, 2)])

/-- Fully split scalar CSR row 134255, above 35533. -/
theorem row_134255 : ordinaryPi (FullData.A.row (134255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35533) := ⟨Elkies28.K28R018.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134255 : Fin 149155) 35533
    Elkies28.K28R018.datum118.translatedRoot Elkies28.K28R018.datum119.translatedRoot Elkies28.K28R018.datum120.translatedRoot
    Elkies28.K28R018.datum118.exponent Elkies28.K28R018.datum119.exponent Elkies28.K28R018.datum120.exponent
    Elkies28.K28R018.datum118.root Elkies28.K28R018.datum119.root Elkies28.K28R018.datum120.root
    3733 3734 3735
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum118 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum118 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum119 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum119 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum120 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum120 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3735, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134255) =
      [(3733, 2), (3734, 2), (3735, 2)])

/-- Fully split scalar CSR row 134256, above 35591. -/
theorem row_134256 : ordinaryPi (FullData.A.row (134256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35591) := ⟨Elkies28.K28R018.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134256 : Fin 149155) 35591
    Elkies28.K28R018.datum122.translatedRoot Elkies28.K28R018.datum123.translatedRoot Elkies28.K28R018.datum124.translatedRoot
    Elkies28.K28R018.datum122.exponent Elkies28.K28R018.datum123.exponent Elkies28.K28R018.datum124.exponent
    Elkies28.K28R018.datum122.root Elkies28.K28R018.datum123.root Elkies28.K28R018.datum124.root
    3737 3738 3739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum122 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum122 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum123 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum123 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum124 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum124 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134256) =
      [(3737, 2), (3738, 2), (3739, 2)])

/-- Fully split scalar CSR row 134257, above 35759. -/
theorem row_134257 : ordinaryPi (FullData.A.row (134257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35759) := ⟨Elkies28.K28R018.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134257 : Fin 149155) 35759
    Elkies28.K28R018.datum131.translatedRoot Elkies28.K28R018.datum132.translatedRoot Elkies28.K28R018.datum133.translatedRoot
    Elkies28.K28R018.datum131.exponent Elkies28.K28R018.datum132.exponent Elkies28.K28R018.datum133.exponent
    Elkies28.K28R018.datum131.root Elkies28.K28R018.datum132.root Elkies28.K28R018.datum133.root
    3746 3747 3748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum131 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum131 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum132 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum132 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum133 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum133 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134257) =
      [(3746, 2), (3747, 2), (3748, 2)])

/-- Fully split scalar CSR row 134258, above 35801. -/
theorem row_134258 : ordinaryPi (FullData.A.row (134258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35801) := ⟨Elkies28.K28R018.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134258 : Fin 149155) 35801
    Elkies28.K28R018.datum136.translatedRoot Elkies28.K28R018.datum137.translatedRoot Elkies28.K28R018.datum138.translatedRoot
    Elkies28.K28R018.datum136.exponent Elkies28.K28R018.datum137.exponent Elkies28.K28R018.datum138.exponent
    Elkies28.K28R018.datum136.root Elkies28.K28R018.datum137.root Elkies28.K28R018.datum138.root
    3751 3752 3753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum136 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum136 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum137 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum137 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum138 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum138 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134258) =
      [(3751, 2), (3752, 2), (3753, 2)])

/-- Fully split scalar CSR row 134259, above 35803. -/
theorem row_134259 : ordinaryPi (FullData.A.row (134259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35803) := ⟨Elkies28.K28R018.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134259 : Fin 149155) 35803
    Elkies28.K28R018.datum139.translatedRoot Elkies28.K28R018.datum140.translatedRoot Elkies28.K28R018.datum141.translatedRoot
    Elkies28.K28R018.datum139.exponent Elkies28.K28R018.datum140.exponent Elkies28.K28R018.datum141.exponent
    Elkies28.K28R018.datum139.root Elkies28.K28R018.datum140.root Elkies28.K28R018.datum141.root
    3754 3755 3756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum139 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum139 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum140 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum140 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum141 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum141 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134259) =
      [(3754, 2), (3755, 2), (3756, 2)])

/-- Fully split scalar CSR row 134260, above 35831. -/
theorem row_134260 : ordinaryPi (FullData.A.row (134260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35831) := ⟨Elkies28.K28R018.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134260 : Fin 149155) 35831
    Elkies28.K28R018.datum143.translatedRoot Elkies28.K28R018.datum144.translatedRoot Elkies28.K28R018.datum145.translatedRoot
    Elkies28.K28R018.datum143.exponent Elkies28.K28R018.datum144.exponent Elkies28.K28R018.datum145.exponent
    Elkies28.K28R018.datum143.root Elkies28.K28R018.datum144.root Elkies28.K28R018.datum145.root
    3758 3759 3760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum143 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum143 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum144 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum144 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum145 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum145 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134260) =
      [(3758, 2), (3759, 2), (3760, 2)])

/-- Fully split scalar CSR row 134261, above 35851. -/
theorem row_134261 : ordinaryPi (FullData.A.row (134261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35851) := ⟨Elkies28.K28R018.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134261 : Fin 149155) 35851
    Elkies28.K28R018.datum147.translatedRoot Elkies28.K28R018.datum148.translatedRoot Elkies28.K28R018.datum149.translatedRoot
    Elkies28.K28R018.datum147.exponent Elkies28.K28R018.datum148.exponent Elkies28.K28R018.datum149.exponent
    Elkies28.K28R018.datum147.root Elkies28.K28R018.datum148.root Elkies28.K28R018.datum149.root
    3762 3763 3764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum147 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum147 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum148 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum148 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum149 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum149 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134261) =
      [(3762, 2), (3763, 2), (3764, 2)])

/-- Fully split scalar CSR row 134262, above 35993. -/
theorem row_134262 : ordinaryPi (FullData.A.row (134262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 35993) := ⟨Elkies28.K28R018.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134262 : Fin 149155) 35993
    Elkies28.K28R018.datum157.translatedRoot Elkies28.K28R018.datum158.translatedRoot Elkies28.K28R018.datum159.translatedRoot
    Elkies28.K28R018.datum157.exponent Elkies28.K28R018.datum158.exponent Elkies28.K28R018.datum159.exponent
    Elkies28.K28R018.datum157.root Elkies28.K28R018.datum158.root Elkies28.K28R018.datum159.root
    3772 3773 3774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum157 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum157 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum158 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum158 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum159 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum159 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134262) =
      [(3772, 2), (3773, 2), (3774, 2)])

/-- Fully split scalar CSR row 134263, above 36083. -/
theorem row_134263 : ordinaryPi (FullData.A.row (134263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36083) := ⟨Elkies28.K28R018.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134263 : Fin 149155) 36083
    Elkies28.K28R018.datum166.translatedRoot Elkies28.K28R018.datum167.translatedRoot Elkies28.K28R018.datum168.translatedRoot
    Elkies28.K28R018.datum166.exponent Elkies28.K28R018.datum167.exponent Elkies28.K28R018.datum168.exponent
    Elkies28.K28R018.datum166.root Elkies28.K28R018.datum167.root Elkies28.K28R018.datum168.root
    3781 3782 3783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum166 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum166 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum167 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum167 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum168 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum168 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134263) =
      [(3781, 2), (3782, 2), (3783, 2)])

/-- Fully split scalar CSR row 134264, above 36293. -/
theorem row_134264 : ordinaryPi (FullData.A.row (134264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36293) := ⟨Elkies28.K28R018.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134264 : Fin 149155) 36293
    Elkies28.K28R018.datum180.translatedRoot Elkies28.K28R018.datum181.translatedRoot Elkies28.K28R018.datum182.translatedRoot
    Elkies28.K28R018.datum180.exponent Elkies28.K28R018.datum181.exponent Elkies28.K28R018.datum182.exponent
    Elkies28.K28R018.datum180.root Elkies28.K28R018.datum181.root Elkies28.K28R018.datum182.root
    3795 3796 3797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum180 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum180 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum181 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum181 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum182 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum182 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134264) =
      [(3795, 2), (3796, 2), (3797, 2)])

/-- Fully split scalar CSR row 134265, above 36299. -/
theorem row_134265 : ordinaryPi (FullData.A.row (134265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36299) := ⟨Elkies28.K28R018.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134265 : Fin 149155) 36299
    Elkies28.K28R018.datum183.translatedRoot Elkies28.K28R018.datum184.translatedRoot Elkies28.K28R018.datum185.translatedRoot
    Elkies28.K28R018.datum183.exponent Elkies28.K28R018.datum184.exponent Elkies28.K28R018.datum185.exponent
    Elkies28.K28R018.datum183.root Elkies28.K28R018.datum184.root Elkies28.K28R018.datum185.root
    3798 3799 3800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum183 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum183 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum184 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum184 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum185 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum185 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134265) =
      [(3798, 2), (3799, 2), (3800, 2)])

/-- Fully split scalar CSR row 134266, above 36341. -/
theorem row_134266 : ordinaryPi (FullData.A.row (134266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36341) := ⟨Elkies28.K28R018.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134266 : Fin 149155) 36341
    Elkies28.K28R018.datum187.translatedRoot Elkies28.K28R018.datum188.translatedRoot Elkies28.K28R018.datum189.translatedRoot
    Elkies28.K28R018.datum187.exponent Elkies28.K28R018.datum188.exponent Elkies28.K28R018.datum189.exponent
    Elkies28.K28R018.datum187.root Elkies28.K28R018.datum188.root Elkies28.K28R018.datum189.root
    3802 3803 3804
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum187 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum187 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum188 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum188 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum189 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum189 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3804, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134266) =
      [(3802, 2), (3803, 2), (3804, 2)])

/-- Fully split scalar CSR row 134267, above 36451. -/
theorem row_134267 : ordinaryPi (FullData.A.row (134267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36451) := ⟨Elkies28.K28R018.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134267 : Fin 149155) 36451
    Elkies28.K28R018.datum192.translatedRoot Elkies28.K28R018.datum193.translatedRoot Elkies28.K28R018.datum194.translatedRoot
    Elkies28.K28R018.datum192.exponent Elkies28.K28R018.datum193.exponent Elkies28.K28R018.datum194.exponent
    Elkies28.K28R018.datum192.root Elkies28.K28R018.datum193.root Elkies28.K28R018.datum194.root
    3807 3808 3809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum192 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum192 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum193 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum193 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum194 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum194 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134267) =
      [(3807, 2), (3808, 2), (3809, 2)])

/-- Fully split scalar CSR row 134268, above 36457. -/
theorem row_134268 : ordinaryPi (FullData.A.row (134268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36457) := ⟨Elkies28.K28R018.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134268 : Fin 149155) 36457
    Elkies28.K28R018.datum195.translatedRoot Elkies28.K28R018.datum196.translatedRoot Elkies28.K28R018.datum197.translatedRoot
    Elkies28.K28R018.datum195.exponent Elkies28.K28R018.datum196.exponent Elkies28.K28R018.datum197.exponent
    Elkies28.K28R018.datum195.root Elkies28.K28R018.datum196.root Elkies28.K28R018.datum197.root
    3810 3811 3812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum195 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum195 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum196 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum196 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum197 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum197 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134268) =
      [(3810, 2), (3811, 2), (3812, 2)])

/-- Fully split scalar CSR row 134269, above 36563. -/
theorem row_134269 : ordinaryPi (FullData.A.row (134269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36563) := ⟨Elkies28.K28R019.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134269 : Fin 149155) 36563
    Elkies28.K28R019.datum005.translatedRoot Elkies28.K28R019.datum006.translatedRoot Elkies28.K28R019.datum007.translatedRoot
    Elkies28.K28R019.datum005.exponent Elkies28.K28R019.datum006.exponent Elkies28.K28R019.datum007.exponent
    Elkies28.K28R019.datum005.root Elkies28.K28R019.datum006.root Elkies28.K28R019.datum007.root
    3820 3821 3822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum005 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum005 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum006 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum006 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum007 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum007 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134269) =
      [(3820, 2), (3821, 2), (3822, 2)])

/-- Fully split scalar CSR row 134270, above 36583. -/
theorem row_134270 : ordinaryPi (FullData.A.row (134270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36583) := ⟨Elkies28.K28R019.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134270 : Fin 149155) 36583
    Elkies28.K28R019.datum009.translatedRoot Elkies28.K28R019.datum010.translatedRoot Elkies28.K28R019.datum011.translatedRoot
    Elkies28.K28R019.datum009.exponent Elkies28.K28R019.datum010.exponent Elkies28.K28R019.datum011.exponent
    Elkies28.K28R019.datum009.root Elkies28.K28R019.datum010.root Elkies28.K28R019.datum011.root
    3824 3825 3826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum009 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum009 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum010 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum010 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum011 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum011 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134270) =
      [(3824, 2), (3825, 2), (3826, 2)])

/-- Fully split scalar CSR row 134271, above 36587. -/
theorem row_134271 : ordinaryPi (FullData.A.row (134271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36587) := ⟨Elkies28.K28R019.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134271 : Fin 149155) 36587
    Elkies28.K28R019.datum012.translatedRoot Elkies28.K28R019.datum013.translatedRoot Elkies28.K28R019.datum014.translatedRoot
    Elkies28.K28R019.datum012.exponent Elkies28.K28R019.datum013.exponent Elkies28.K28R019.datum014.exponent
    Elkies28.K28R019.datum012.root Elkies28.K28R019.datum013.root Elkies28.K28R019.datum014.root
    3827 3828 3829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum012 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum012 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum013 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum013 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum014 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum014 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134271) =
      [(3827, 2), (3828, 2), (3829, 2)])

/-- Fully split scalar CSR row 134272, above 36713. -/
theorem row_134272 : ordinaryPi (FullData.A.row (134272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36713) := ⟨Elkies28.K28R019.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134272 : Fin 149155) 36713
    Elkies28.K28R019.datum021.translatedRoot Elkies28.K28R019.datum022.translatedRoot Elkies28.K28R019.datum023.translatedRoot
    Elkies28.K28R019.datum021.exponent Elkies28.K28R019.datum022.exponent Elkies28.K28R019.datum023.exponent
    Elkies28.K28R019.datum021.root Elkies28.K28R019.datum022.root Elkies28.K28R019.datum023.root
    3836 3837 3838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum021 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum021 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum022 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum022 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum023 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum023 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134272) =
      [(3836, 2), (3837, 2), (3838, 2)])

/-- Fully split scalar CSR row 134273, above 36721. -/
theorem row_134273 : ordinaryPi (FullData.A.row (134273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36721) := ⟨Elkies28.K28R019.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134273 : Fin 149155) 36721
    Elkies28.K28R019.datum024.translatedRoot Elkies28.K28R019.datum025.translatedRoot Elkies28.K28R019.datum026.translatedRoot
    Elkies28.K28R019.datum024.exponent Elkies28.K28R019.datum025.exponent Elkies28.K28R019.datum026.exponent
    Elkies28.K28R019.datum024.root Elkies28.K28R019.datum025.root Elkies28.K28R019.datum026.root
    3839 3840 3841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum024 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum024 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum025 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum025 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum026 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum026 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134273) =
      [(3839, 2), (3840, 2), (3841, 2)])

/-- Fully split scalar CSR row 134274, above 36761. -/
theorem row_134274 : ordinaryPi (FullData.A.row (134274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36761) := ⟨Elkies28.K28R019.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134274 : Fin 149155) 36761
    Elkies28.K28R019.datum027.translatedRoot Elkies28.K28R019.datum028.translatedRoot Elkies28.K28R019.datum029.translatedRoot
    Elkies28.K28R019.datum027.exponent Elkies28.K28R019.datum028.exponent Elkies28.K28R019.datum029.exponent
    Elkies28.K28R019.datum027.root Elkies28.K28R019.datum028.root Elkies28.K28R019.datum029.root
    3842 3843 3844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum027 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum027 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum028 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum028 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum029 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum029 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134274) =
      [(3842, 2), (3843, 2), (3844, 2)])

/-- Fully split scalar CSR row 134275, above 36877. -/
theorem row_134275 : ordinaryPi (FullData.A.row (134275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36877) := ⟨Elkies28.K28R019.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134275 : Fin 149155) 36877
    Elkies28.K28R019.datum036.translatedRoot Elkies28.K28R019.datum037.translatedRoot Elkies28.K28R019.datum038.translatedRoot
    Elkies28.K28R019.datum036.exponent Elkies28.K28R019.datum037.exponent Elkies28.K28R019.datum038.exponent
    Elkies28.K28R019.datum036.root Elkies28.K28R019.datum037.root Elkies28.K28R019.datum038.root
    3851 3852 3853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum036 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum036 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum037 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum037 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum038 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum038 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134275) =
      [(3851, 2), (3852, 2), (3853, 2)])

/-- Fully split scalar CSR row 134276, above 36929. -/
theorem row_134276 : ordinaryPi (FullData.A.row (134276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 36929) := ⟨Elkies28.K28R019.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134276 : Fin 149155) 36929
    Elkies28.K28R019.datum041.translatedRoot Elkies28.K28R019.datum042.translatedRoot Elkies28.K28R019.datum043.translatedRoot
    Elkies28.K28R019.datum041.exponent Elkies28.K28R019.datum042.exponent Elkies28.K28R019.datum043.exponent
    Elkies28.K28R019.datum041.root Elkies28.K28R019.datum042.root Elkies28.K28R019.datum043.root
    3856 3857 3858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum041 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum041 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum042 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum042 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum043 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum043 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134276) =
      [(3856, 2), (3857, 2), (3858, 2)])

/-- Fully split scalar CSR row 134277, above 37039. -/
theorem row_134277 : ordinaryPi (FullData.A.row (134277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37039) := ⟨Elkies28.K28R019.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134277 : Fin 149155) 37039
    Elkies28.K28R019.datum051.translatedRoot Elkies28.K28R019.datum052.translatedRoot Elkies28.K28R019.datum053.translatedRoot
    Elkies28.K28R019.datum051.exponent Elkies28.K28R019.datum052.exponent Elkies28.K28R019.datum053.exponent
    Elkies28.K28R019.datum051.root Elkies28.K28R019.datum052.root Elkies28.K28R019.datum053.root
    3866 3867 3868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum051 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum051 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum052 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum052 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum053 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum053 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134277) =
      [(3866, 2), (3867, 2), (3868, 2)])

/-- Fully split scalar CSR row 134278, above 37123. -/
theorem row_134278 : ordinaryPi (FullData.A.row (134278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37123) := ⟨Elkies28.K28R019.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134278 : Fin 149155) 37123
    Elkies28.K28R019.datum057.translatedRoot Elkies28.K28R019.datum058.translatedRoot Elkies28.K28R019.datum059.translatedRoot
    Elkies28.K28R019.datum057.exponent Elkies28.K28R019.datum058.exponent Elkies28.K28R019.datum059.exponent
    Elkies28.K28R019.datum057.root Elkies28.K28R019.datum058.root Elkies28.K28R019.datum059.root
    3872 3873 3874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum057 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum057 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum058 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum058 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum059 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum059 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134278) =
      [(3872, 2), (3873, 2), (3874, 2)])

/-- Fully split scalar CSR row 134279, above 37181. -/
theorem row_134279 : ordinaryPi (FullData.A.row (134279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37181) := ⟨Elkies28.K28R019.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134279 : Fin 149155) 37181
    Elkies28.K28R019.datum061.translatedRoot Elkies28.K28R019.datum062.translatedRoot Elkies28.K28R019.datum063.translatedRoot
    Elkies28.K28R019.datum061.exponent Elkies28.K28R019.datum062.exponent Elkies28.K28R019.datum063.exponent
    Elkies28.K28R019.datum061.root Elkies28.K28R019.datum062.root Elkies28.K28R019.datum063.root
    3876 3877 3878
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum061 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum061 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum062 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum062 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum063 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum063 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3878, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134279) =
      [(3876, 2), (3877, 2), (3878, 2)])

/-- Fully split scalar CSR row 134280, above 37243. -/
theorem row_134280 : ordinaryPi (FullData.A.row (134280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37243) := ⟨Elkies28.K28R019.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134280 : Fin 149155) 37243
    Elkies28.K28R019.datum067.translatedRoot Elkies28.K28R019.datum068.translatedRoot Elkies28.K28R019.datum069.translatedRoot
    Elkies28.K28R019.datum067.exponent Elkies28.K28R019.datum068.exponent Elkies28.K28R019.datum069.exponent
    Elkies28.K28R019.datum067.root Elkies28.K28R019.datum068.root Elkies28.K28R019.datum069.root
    3882 3883 3884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum067 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum067 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum068 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum068 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum069 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum069 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134280) =
      [(3882, 2), (3883, 2), (3884, 2)])

/-- Fully split scalar CSR row 134281, above 37409. -/
theorem row_134281 : ordinaryPi (FullData.A.row (134281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37409) := ⟨Elkies28.K28R019.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134281 : Fin 149155) 37409
    Elkies28.K28R019.datum079.translatedRoot Elkies28.K28R019.datum080.translatedRoot Elkies28.K28R019.datum081.translatedRoot
    Elkies28.K28R019.datum079.exponent Elkies28.K28R019.datum080.exponent Elkies28.K28R019.datum081.exponent
    Elkies28.K28R019.datum079.root Elkies28.K28R019.datum080.root Elkies28.K28R019.datum081.root
    3894 3895 3896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum079 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum079 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum079 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum080 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum080 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum081 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum081 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134281) =
      [(3894, 2), (3895, 2), (3896, 2)])

/-- Fully split scalar CSR row 134282, above 37493. -/
theorem row_134282 : ordinaryPi (FullData.A.row (134282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37493) := ⟨Elkies28.K28R019.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134282 : Fin 149155) 37493
    Elkies28.K28R019.datum085.translatedRoot Elkies28.K28R019.datum086.translatedRoot Elkies28.K28R019.datum087.translatedRoot
    Elkies28.K28R019.datum085.exponent Elkies28.K28R019.datum086.exponent Elkies28.K28R019.datum087.exponent
    Elkies28.K28R019.datum085.root Elkies28.K28R019.datum086.root Elkies28.K28R019.datum087.root
    3900 3901 3902
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum085 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum085 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum086 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum086 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum087 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum087 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3902, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134282) =
      [(3900, 2), (3901, 2), (3902, 2)])

/-- Fully split scalar CSR row 134283, above 37549. -/
theorem row_134283 : ordinaryPi (FullData.A.row (134283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37549) := ⟨Elkies28.K28R019.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134283 : Fin 149155) 37549
    Elkies28.K28R019.datum093.translatedRoot Elkies28.K28R019.datum094.translatedRoot Elkies28.K28R019.datum095.translatedRoot
    Elkies28.K28R019.datum093.exponent Elkies28.K28R019.datum094.exponent Elkies28.K28R019.datum095.exponent
    Elkies28.K28R019.datum093.root Elkies28.K28R019.datum094.root Elkies28.K28R019.datum095.root
    3908 3909 3910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum093 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum093 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum094 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum094 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum095 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum095 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134283) =
      [(3908, 2), (3909, 2), (3910, 2)])

/-- Fully split scalar CSR row 134284, above 37619. -/
theorem row_134284 : ordinaryPi (FullData.A.row (134284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37619) := ⟨Elkies28.K28R019.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134284 : Fin 149155) 37619
    Elkies28.K28R019.datum101.translatedRoot Elkies28.K28R019.datum102.translatedRoot Elkies28.K28R019.datum103.translatedRoot
    Elkies28.K28R019.datum101.exponent Elkies28.K28R019.datum102.exponent Elkies28.K28R019.datum103.exponent
    Elkies28.K28R019.datum101.root Elkies28.K28R019.datum102.root Elkies28.K28R019.datum103.root
    3916 3917 3918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum101 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum101 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum102 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum102 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum103 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum103 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134284) =
      [(3916, 2), (3917, 2), (3918, 2)])

/-- Fully split scalar CSR row 134285, above 37657. -/
theorem row_134285 : ordinaryPi (FullData.A.row (134285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37657) := ⟨Elkies28.K28R019.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134285 : Fin 149155) 37657
    Elkies28.K28R019.datum105.translatedRoot Elkies28.K28R019.datum106.translatedRoot Elkies28.K28R019.datum107.translatedRoot
    Elkies28.K28R019.datum105.exponent Elkies28.K28R019.datum106.exponent Elkies28.K28R019.datum107.exponent
    Elkies28.K28R019.datum105.root Elkies28.K28R019.datum106.root Elkies28.K28R019.datum107.root
    3920 3921 3922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum105 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum105 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum106 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum106 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum107 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum107 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134285) =
      [(3920, 2), (3921, 2), (3922, 2)])

/-- Fully split scalar CSR row 134286, above 37693. -/
theorem row_134286 : ordinaryPi (FullData.A.row (134286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37693) := ⟨Elkies28.K28R019.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134286 : Fin 149155) 37693
    Elkies28.K28R019.datum109.translatedRoot Elkies28.K28R019.datum110.translatedRoot Elkies28.K28R019.datum111.translatedRoot
    Elkies28.K28R019.datum109.exponent Elkies28.K28R019.datum110.exponent Elkies28.K28R019.datum111.exponent
    Elkies28.K28R019.datum109.root Elkies28.K28R019.datum110.root Elkies28.K28R019.datum111.root
    3924 3925 3926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum109 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum109 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum110 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum110 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum111 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum111 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134286) =
      [(3924, 2), (3925, 2), (3926, 2)])

/-- Fully split scalar CSR row 134287, above 37783. -/
theorem row_134287 : ordinaryPi (FullData.A.row (134287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37783) := ⟨Elkies28.K28R019.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134287 : Fin 149155) 37783
    Elkies28.K28R019.datum114.translatedRoot Elkies28.K28R019.datum115.translatedRoot Elkies28.K28R019.datum116.translatedRoot
    Elkies28.K28R019.datum114.exponent Elkies28.K28R019.datum115.exponent Elkies28.K28R019.datum116.exponent
    Elkies28.K28R019.datum114.root Elkies28.K28R019.datum115.root Elkies28.K28R019.datum116.root
    3929 3930 3931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum114 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum114 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum115 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum115 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum116 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum116 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134287) =
      [(3929, 2), (3930, 2), (3931, 2)])

/-- Fully split scalar CSR row 134288, above 37847. -/
theorem row_134288 : ordinaryPi (FullData.A.row (134288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37847) := ⟨Elkies28.K28R019.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134288 : Fin 149155) 37847
    Elkies28.K28R019.datum119.translatedRoot Elkies28.K28R019.datum120.translatedRoot Elkies28.K28R019.datum121.translatedRoot
    Elkies28.K28R019.datum119.exponent Elkies28.K28R019.datum120.exponent Elkies28.K28R019.datum121.exponent
    Elkies28.K28R019.datum119.root Elkies28.K28R019.datum120.root Elkies28.K28R019.datum121.root
    3934 3935 3936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum119 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum119 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum120 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum120 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum121 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum121 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134288) =
      [(3934, 2), (3935, 2), (3936, 2)])

/-- Fully split scalar CSR row 134289, above 37957. -/
theorem row_134289 : ordinaryPi (FullData.A.row (134289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 37957) := ⟨Elkies28.K28R019.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134289 : Fin 149155) 37957
    Elkies28.K28R019.datum128.translatedRoot Elkies28.K28R019.datum129.translatedRoot Elkies28.K28R019.datum130.translatedRoot
    Elkies28.K28R019.datum128.exponent Elkies28.K28R019.datum129.exponent Elkies28.K28R019.datum130.exponent
    Elkies28.K28R019.datum128.root Elkies28.K28R019.datum129.root Elkies28.K28R019.datum130.root
    3943 3944 3945
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum128 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum128 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum129 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum129 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum130 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum130 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3945, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134289) =
      [(3943, 2), (3944, 2), (3945, 2)])

/-- Fully split scalar CSR row 134290, above 38167. -/
theorem row_134290 : ordinaryPi (FullData.A.row (134290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38167) := ⟨Elkies28.K28R019.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134290 : Fin 149155) 38167
    Elkies28.K28R019.datum141.translatedRoot Elkies28.K28R019.datum142.translatedRoot Elkies28.K28R019.datum143.translatedRoot
    Elkies28.K28R019.datum141.exponent Elkies28.K28R019.datum142.exponent Elkies28.K28R019.datum143.exponent
    Elkies28.K28R019.datum141.root Elkies28.K28R019.datum142.root Elkies28.K28R019.datum143.root
    3956 3957 3958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum141 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum141 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum142 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum142 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum143 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum143 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134290) =
      [(3956, 2), (3957, 2), (3958, 2)])

/-- Fully split scalar CSR row 134291, above 38231. -/
theorem row_134291 : ordinaryPi (FullData.A.row (134291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38231) := ⟨Elkies28.K28R019.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134291 : Fin 149155) 38231
    Elkies28.K28R019.datum147.translatedRoot Elkies28.K28R019.datum148.translatedRoot Elkies28.K28R019.datum149.translatedRoot
    Elkies28.K28R019.datum147.exponent Elkies28.K28R019.datum148.exponent Elkies28.K28R019.datum149.exponent
    Elkies28.K28R019.datum147.root Elkies28.K28R019.datum148.root Elkies28.K28R019.datum149.root
    3962 3963 3964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum147 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum147 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum148 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum148 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum149 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum149 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134291) =
      [(3962, 2), (3963, 2), (3964, 2)])

/-- Fully split scalar CSR row 134292, above 38273. -/
theorem row_134292 : ordinaryPi (FullData.A.row (134292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38273) := ⟨Elkies28.K28R019.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134292 : Fin 149155) 38273
    Elkies28.K28R019.datum151.translatedRoot Elkies28.K28R019.datum152.translatedRoot Elkies28.K28R019.datum153.translatedRoot
    Elkies28.K28R019.datum151.exponent Elkies28.K28R019.datum152.exponent Elkies28.K28R019.datum153.exponent
    Elkies28.K28R019.datum151.root Elkies28.K28R019.datum152.root Elkies28.K28R019.datum153.root
    3966 3967 3968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum151 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum151 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum152 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum152 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum153 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum153 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134292) =
      [(3966, 2), (3967, 2), (3968, 2)])

/-- Fully split scalar CSR row 134293, above 38327. -/
theorem row_134293 : ordinaryPi (FullData.A.row (134293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38327) := ⟨Elkies28.K28R019.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134293 : Fin 149155) 38327
    Elkies28.K28R019.datum157.translatedRoot Elkies28.K28R019.datum158.translatedRoot Elkies28.K28R019.datum159.translatedRoot
    Elkies28.K28R019.datum157.exponent Elkies28.K28R019.datum158.exponent Elkies28.K28R019.datum159.exponent
    Elkies28.K28R019.datum157.root Elkies28.K28R019.datum158.root Elkies28.K28R019.datum159.root
    3972 3973 3974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum157 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum157 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum158 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum158 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum159 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum159 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134293) =
      [(3972, 2), (3973, 2), (3974, 2)])

/-- Fully split scalar CSR row 134294, above 38377. -/
theorem row_134294 : ordinaryPi (FullData.A.row (134294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38377) := ⟨Elkies28.K28R019.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134294 : Fin 149155) 38377
    Elkies28.K28R019.datum162.translatedRoot Elkies28.K28R019.datum163.translatedRoot Elkies28.K28R019.datum164.translatedRoot
    Elkies28.K28R019.datum162.exponent Elkies28.K28R019.datum163.exponent Elkies28.K28R019.datum164.exponent
    Elkies28.K28R019.datum162.root Elkies28.K28R019.datum163.root Elkies28.K28R019.datum164.root
    3977 3978 3979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum162 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum162 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum163 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum163 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum164 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum164 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134294) =
      [(3977, 2), (3978, 2), (3979, 2)])

/-- Fully split scalar CSR row 134295, above 38393. -/
theorem row_134295 : ordinaryPi (FullData.A.row (134295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38393) := ⟨Elkies28.K28R019.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134295 : Fin 149155) 38393
    Elkies28.K28R019.datum165.translatedRoot Elkies28.K28R019.datum166.translatedRoot Elkies28.K28R019.datum167.translatedRoot
    Elkies28.K28R019.datum165.exponent Elkies28.K28R019.datum166.exponent Elkies28.K28R019.datum167.exponent
    Elkies28.K28R019.datum165.root Elkies28.K28R019.datum166.root Elkies28.K28R019.datum167.root
    3980 3981 3982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum165 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum165 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum166 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum166 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum167 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum167 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134295) =
      [(3980, 2), (3981, 2), (3982, 2)])

/-- Fully split scalar CSR row 134296, above 38639. -/
theorem row_134296 : ordinaryPi (FullData.A.row (134296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38639) := ⟨Elkies28.K28R019.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134296 : Fin 149155) 38639
    Elkies28.K28R019.datum175.translatedRoot Elkies28.K28R019.datum176.translatedRoot Elkies28.K28R019.datum177.translatedRoot
    Elkies28.K28R019.datum175.exponent Elkies28.K28R019.datum176.exponent Elkies28.K28R019.datum177.exponent
    Elkies28.K28R019.datum175.root Elkies28.K28R019.datum176.root Elkies28.K28R019.datum177.root
    3990 3991 3992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum175 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum175 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum176 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum176 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum177 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum177 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134296) =
      [(3990, 2), (3991, 2), (3992, 2)])

/-- Fully split scalar CSR row 134297, above 38671. -/
theorem row_134297 : ordinaryPi (FullData.A.row (134297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38671) := ⟨Elkies28.K28R019.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134297 : Fin 149155) 38671
    Elkies28.K28R019.datum179.translatedRoot Elkies28.K28R019.datum180.translatedRoot Elkies28.K28R019.datum181.translatedRoot
    Elkies28.K28R019.datum179.exponent Elkies28.K28R019.datum180.exponent Elkies28.K28R019.datum181.exponent
    Elkies28.K28R019.datum179.root Elkies28.K28R019.datum180.root Elkies28.K28R019.datum181.root
    3994 3995 3996
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum179 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum179 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum180 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum180 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum181 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum181 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3996, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134297) =
      [(3994, 2), (3995, 2), (3996, 2)])

/-- Fully split scalar CSR row 134298, above 38677. -/
theorem row_134298 : ordinaryPi (FullData.A.row (134298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38677) := ⟨Elkies28.K28R019.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134298 : Fin 149155) 38677
    Elkies28.K28R019.datum182.translatedRoot Elkies28.K28R019.datum183.translatedRoot Elkies28.K28R019.datum184.translatedRoot
    Elkies28.K28R019.datum182.exponent Elkies28.K28R019.datum183.exponent Elkies28.K28R019.datum184.exponent
    Elkies28.K28R019.datum182.root Elkies28.K28R019.datum183.root Elkies28.K28R019.datum184.root
    3997 3998 3999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum182 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum182 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum183 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum183 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum184 ∈ Elkies28.K28C019.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum184 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134298) =
      [(3997, 2), (3998, 2), (3999, 2)])

/-- Fully split scalar CSR row 134299, above 38749. -/
theorem row_134299 : ordinaryPi (FullData.A.row (134299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38749) := ⟨Elkies28.K28R019.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134299 : Fin 149155) 38749
    Elkies28.K28R019.datum192.translatedRoot Elkies28.K28R019.datum193.translatedRoot Elkies28.K28R019.datum194.translatedRoot
    Elkies28.K28R019.datum192.exponent Elkies28.K28R019.datum193.exponent Elkies28.K28R019.datum194.exponent
    Elkies28.K28R019.datum192.root Elkies28.K28R019.datum193.root Elkies28.K28R019.datum194.root
    4007 4008 4009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum192 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum192 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum193 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum193 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum194 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum194 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134299) =
      [(4007, 2), (4008, 2), (4009, 2)])

/-- Fully split scalar CSR row 134300, above 38833. -/
theorem row_134300 : ordinaryPi (FullData.A.row (134300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38833) := ⟨Elkies28.K28R019.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134300 : Fin 149155) 38833
    Elkies28.K28R019.datum199.translatedRoot Elkies28.K28R020.datum000.translatedRoot Elkies28.K28R020.datum001.translatedRoot
    Elkies28.K28R019.datum199.exponent Elkies28.K28R020.datum000.exponent Elkies28.K28R020.datum001.exponent
    Elkies28.K28R019.datum199.root Elkies28.K28R020.datum000.root Elkies28.K28R020.datum001.root
    4014 4015 4016
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum199 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum199 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R019.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R019.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum000 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum000 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum001 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum001 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4016, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134300) =
      [(4014, 2), (4015, 2), (4016, 2)])

/-- Fully split scalar CSR row 134301, above 38891. -/
theorem row_134301 : ordinaryPi (FullData.A.row (134301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38891) := ⟨Elkies28.K28R020.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134301 : Fin 149155) 38891
    Elkies28.K28R020.datum005.translatedRoot Elkies28.K28R020.datum006.translatedRoot Elkies28.K28R020.datum007.translatedRoot
    Elkies28.K28R020.datum005.exponent Elkies28.K28R020.datum006.exponent Elkies28.K28R020.datum007.exponent
    Elkies28.K28R020.datum005.root Elkies28.K28R020.datum006.root Elkies28.K28R020.datum007.root
    4020 4021 4022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum005 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum005 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum006 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum006 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum007 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum007 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134301) =
      [(4020, 2), (4021, 2), (4022, 2)])

/-- Fully split scalar CSR row 134302, above 38953. -/
theorem row_134302 : ordinaryPi (FullData.A.row (134302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38953) := ⟨Elkies28.K28R020.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134302 : Fin 149155) 38953
    Elkies28.K28R020.datum011.translatedRoot Elkies28.K28R020.datum012.translatedRoot Elkies28.K28R020.datum013.translatedRoot
    Elkies28.K28R020.datum011.exponent Elkies28.K28R020.datum012.exponent Elkies28.K28R020.datum013.exponent
    Elkies28.K28R020.datum011.root Elkies28.K28R020.datum012.root Elkies28.K28R020.datum013.root
    4026 4027 4028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum011 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum011 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum012 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum012 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum013 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum013 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134302) =
      [(4026, 2), (4027, 2), (4028, 2)])

/-- Fully split scalar CSR row 134303, above 38977. -/
theorem row_134303 : ordinaryPi (FullData.A.row (134303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 38977) := ⟨Elkies28.K28R020.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134303 : Fin 149155) 38977
    Elkies28.K28R020.datum014.translatedRoot Elkies28.K28R020.datum015.translatedRoot Elkies28.K28R020.datum016.translatedRoot
    Elkies28.K28R020.datum014.exponent Elkies28.K28R020.datum015.exponent Elkies28.K28R020.datum016.exponent
    Elkies28.K28R020.datum014.root Elkies28.K28R020.datum015.root Elkies28.K28R020.datum016.root
    4029 4030 4031
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum014 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum014 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum015 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum015 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum016 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum016 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4031, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134303) =
      [(4029, 2), (4030, 2), (4031, 2)])

/-- Fully split scalar CSR row 134304, above 39019. -/
theorem row_134304 : ordinaryPi (FullData.A.row (134304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39019) := ⟨Elkies28.K28R020.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134304 : Fin 149155) 39019
    Elkies28.K28R020.datum018.translatedRoot Elkies28.K28R020.datum019.translatedRoot Elkies28.K28R020.datum020.translatedRoot
    Elkies28.K28R020.datum018.exponent Elkies28.K28R020.datum019.exponent Elkies28.K28R020.datum020.exponent
    Elkies28.K28R020.datum018.root Elkies28.K28R020.datum019.root Elkies28.K28R020.datum020.root
    4033 4034 4035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum018 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum018 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum019 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum019 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum020 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum020 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134304) =
      [(4033, 2), (4034, 2), (4035, 2)])

/-- Fully split scalar CSR row 134305, above 39199. -/
theorem row_134305 : ordinaryPi (FullData.A.row (134305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39199) := ⟨Elkies28.K28R020.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134305 : Fin 149155) 39199
    Elkies28.K28R020.datum029.translatedRoot Elkies28.K28R020.datum030.translatedRoot Elkies28.K28R020.datum031.translatedRoot
    Elkies28.K28R020.datum029.exponent Elkies28.K28R020.datum030.exponent Elkies28.K28R020.datum031.exponent
    Elkies28.K28R020.datum029.root Elkies28.K28R020.datum030.root Elkies28.K28R020.datum031.root
    4044 4045 4046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum029 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum029 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum030 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum030 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum031 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum031 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134305) =
      [(4044, 2), (4045, 2), (4046, 2)])

/-- Fully split scalar CSR row 134306, above 39301. -/
theorem row_134306 : ordinaryPi (FullData.A.row (134306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39301) := ⟨Elkies28.K28R020.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134306 : Fin 149155) 39301
    Elkies28.K28R020.datum038.translatedRoot Elkies28.K28R020.datum039.translatedRoot Elkies28.K28R020.datum040.translatedRoot
    Elkies28.K28R020.datum038.exponent Elkies28.K28R020.datum039.exponent Elkies28.K28R020.datum040.exponent
    Elkies28.K28R020.datum038.root Elkies28.K28R020.datum039.root Elkies28.K28R020.datum040.root
    4053 4054 4055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum038 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum038 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum039 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum039 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum040 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum040 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134306) =
      [(4053, 2), (4054, 2), (4055, 2)])

/-- Fully split scalar CSR row 134307, above 39317. -/
theorem row_134307 : ordinaryPi (FullData.A.row (134307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39317) := ⟨Elkies28.K28R020.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134307 : Fin 149155) 39317
    Elkies28.K28R020.datum042.translatedRoot Elkies28.K28R020.datum043.translatedRoot Elkies28.K28R020.datum044.translatedRoot
    Elkies28.K28R020.datum042.exponent Elkies28.K28R020.datum043.exponent Elkies28.K28R020.datum044.exponent
    Elkies28.K28R020.datum042.root Elkies28.K28R020.datum043.root Elkies28.K28R020.datum044.root
    4057 4058 4059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum042 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum042 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum043 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum043 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum044 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum044 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134307) =
      [(4057, 2), (4058, 2), (4059, 2)])

/-- Fully split scalar CSR row 134308, above 39323. -/
theorem row_134308 : ordinaryPi (FullData.A.row (134308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39323) := ⟨Elkies28.K28R020.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134308 : Fin 149155) 39323
    Elkies28.K28R020.datum045.translatedRoot Elkies28.K28R020.datum046.translatedRoot Elkies28.K28R020.datum047.translatedRoot
    Elkies28.K28R020.datum045.exponent Elkies28.K28R020.datum046.exponent Elkies28.K28R020.datum047.exponent
    Elkies28.K28R020.datum045.root Elkies28.K28R020.datum046.root Elkies28.K28R020.datum047.root
    4060 4061 4062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum045 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum045 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum046 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum046 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum047 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum047 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134308) =
      [(4060, 2), (4061, 2), (4062, 2)])

/-- Fully split scalar CSR row 134309, above 39371. -/
theorem row_134309 : ordinaryPi (FullData.A.row (134309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39371) := ⟨Elkies28.K28R020.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134309 : Fin 149155) 39371
    Elkies28.K28R020.datum051.translatedRoot Elkies28.K28R020.datum052.translatedRoot Elkies28.K28R020.datum053.translatedRoot
    Elkies28.K28R020.datum051.exponent Elkies28.K28R020.datum052.exponent Elkies28.K28R020.datum053.exponent
    Elkies28.K28R020.datum051.root Elkies28.K28R020.datum052.root Elkies28.K28R020.datum053.root
    4066 4067 4068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum051 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum051 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum052 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum052 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum053 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum053 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134309) =
      [(4066, 2), (4067, 2), (4068, 2)])

/-- Fully split scalar CSR row 134310, above 39397. -/
theorem row_134310 : ordinaryPi (FullData.A.row (134310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39397) := ⟨Elkies28.K28R020.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134310 : Fin 149155) 39397
    Elkies28.K28R020.datum056.translatedRoot Elkies28.K28R020.datum057.translatedRoot Elkies28.K28R020.datum058.translatedRoot
    Elkies28.K28R020.datum056.exponent Elkies28.K28R020.datum057.exponent Elkies28.K28R020.datum058.exponent
    Elkies28.K28R020.datum056.root Elkies28.K28R020.datum057.root Elkies28.K28R020.datum058.root
    4071 4072 4073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum056 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum056 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum057 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum057 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum058 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum058 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134310) =
      [(4071, 2), (4072, 2), (4073, 2)])

/-- Fully split scalar CSR row 134311, above 39461. -/
theorem row_134311 : ordinaryPi (FullData.A.row (134311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39461) := ⟨Elkies28.K28R020.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134311 : Fin 149155) 39461
    Elkies28.K28R020.datum061.translatedRoot Elkies28.K28R020.datum062.translatedRoot Elkies28.K28R020.datum063.translatedRoot
    Elkies28.K28R020.datum061.exponent Elkies28.K28R020.datum062.exponent Elkies28.K28R020.datum063.exponent
    Elkies28.K28R020.datum061.root Elkies28.K28R020.datum062.root Elkies28.K28R020.datum063.root
    4076 4077 4078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum061 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum061 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum062 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum062 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum063 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum063 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134311) =
      [(4076, 2), (4077, 2), (4078, 2)])

/-- Fully split scalar CSR row 134312, above 39659. -/
theorem row_134312 : ordinaryPi (FullData.A.row (134312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39659) := ⟨Elkies28.K28R020.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134312 : Fin 149155) 39659
    Elkies28.K28R020.datum068.translatedRoot Elkies28.K28R020.datum069.translatedRoot Elkies28.K28R020.datum070.translatedRoot
    Elkies28.K28R020.datum068.exponent Elkies28.K28R020.datum069.exponent Elkies28.K28R020.datum070.exponent
    Elkies28.K28R020.datum068.root Elkies28.K28R020.datum069.root Elkies28.K28R020.datum070.root
    4083 4084 4085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum068 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum068 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum069 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum069 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum070 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum070 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134312) =
      [(4083, 2), (4084, 2), (4085, 2)])

/-- Fully split scalar CSR row 134313, above 39821. -/
theorem row_134313 : ordinaryPi (FullData.A.row (134313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39821) := ⟨Elkies28.K28R020.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134313 : Fin 149155) 39821
    Elkies28.K28R020.datum081.translatedRoot Elkies28.K28R020.datum082.translatedRoot Elkies28.K28R020.datum083.translatedRoot
    Elkies28.K28R020.datum081.exponent Elkies28.K28R020.datum082.exponent Elkies28.K28R020.datum083.exponent
    Elkies28.K28R020.datum081.root Elkies28.K28R020.datum082.root Elkies28.K28R020.datum083.root
    4096 4097 4098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum081 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum081 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum082 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum082 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum083 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum083 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134313) =
      [(4096, 2), (4097, 2), (4098, 2)])

/-- Fully split scalar CSR row 134314, above 39863. -/
theorem row_134314 : ordinaryPi (FullData.A.row (134314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39863) := ⟨Elkies28.K28R020.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134314 : Fin 149155) 39863
    Elkies28.K28R020.datum088.translatedRoot Elkies28.K28R020.datum089.translatedRoot Elkies28.K28R020.datum090.translatedRoot
    Elkies28.K28R020.datum088.exponent Elkies28.K28R020.datum089.exponent Elkies28.K28R020.datum090.exponent
    Elkies28.K28R020.datum088.root Elkies28.K28R020.datum089.root Elkies28.K28R020.datum090.root
    4103 4104 4105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum088 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum088 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum089 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum089 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum090 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum090 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134314) =
      [(4103, 2), (4104, 2), (4105, 2)])

/-- Fully split scalar CSR row 134315, above 39883. -/
theorem row_134315 : ordinaryPi (FullData.A.row (134315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39883) := ⟨Elkies28.K28R020.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134315 : Fin 149155) 39883
    Elkies28.K28R020.datum092.translatedRoot Elkies28.K28R020.datum093.translatedRoot Elkies28.K28R020.datum094.translatedRoot
    Elkies28.K28R020.datum092.exponent Elkies28.K28R020.datum093.exponent Elkies28.K28R020.datum094.exponent
    Elkies28.K28R020.datum092.root Elkies28.K28R020.datum093.root Elkies28.K28R020.datum094.root
    4107 4108 4109
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum092 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum092 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum093 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum093 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum094 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum094 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4109, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134315) =
      [(4107, 2), (4108, 2), (4109, 2)])

/-- Fully split scalar CSR row 134316, above 39887. -/
theorem row_134316 : ordinaryPi (FullData.A.row (134316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39887) := ⟨Elkies28.K28R020.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134316 : Fin 149155) 39887
    Elkies28.K28R020.datum095.translatedRoot Elkies28.K28R020.datum096.translatedRoot Elkies28.K28R020.datum097.translatedRoot
    Elkies28.K28R020.datum095.exponent Elkies28.K28R020.datum096.exponent Elkies28.K28R020.datum097.exponent
    Elkies28.K28R020.datum095.root Elkies28.K28R020.datum096.root Elkies28.K28R020.datum097.root
    4110 4111 4112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum095 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum095 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum096 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum096 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum097 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum097 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134316) =
      [(4110, 2), (4111, 2), (4112, 2)])

/-- Fully split scalar CSR row 134317, above 39929. -/
theorem row_134317 : ordinaryPi (FullData.A.row (134317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39929) := ⟨Elkies28.K28R020.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134317 : Fin 149155) 39929
    Elkies28.K28R020.datum098.translatedRoot Elkies28.K28R020.datum099.translatedRoot Elkies28.K28R020.datum100.translatedRoot
    Elkies28.K28R020.datum098.exponent Elkies28.K28R020.datum099.exponent Elkies28.K28R020.datum100.exponent
    Elkies28.K28R020.datum098.root Elkies28.K28R020.datum099.root Elkies28.K28R020.datum100.root
    4113 4114 4115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum098 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum098 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum099 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum099 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum100 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum100 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134317) =
      [(4113, 2), (4114, 2), (4115, 2)])

/-- Fully split scalar CSR row 134318, above 39937. -/
theorem row_134318 : ordinaryPi (FullData.A.row (134318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39937) := ⟨Elkies28.K28R020.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134318 : Fin 149155) 39937
    Elkies28.K28R020.datum101.translatedRoot Elkies28.K28R020.datum102.translatedRoot Elkies28.K28R020.datum103.translatedRoot
    Elkies28.K28R020.datum101.exponent Elkies28.K28R020.datum102.exponent Elkies28.K28R020.datum103.exponent
    Elkies28.K28R020.datum101.root Elkies28.K28R020.datum102.root Elkies28.K28R020.datum103.root
    4116 4117 4118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum101 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum101 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum102 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum102 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum103 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum103 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134318) =
      [(4116, 2), (4117, 2), (4118, 2)])

/-- Fully split scalar CSR row 134319, above 39953. -/
theorem row_134319 : ordinaryPi (FullData.A.row (134319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 39953) := ⟨Elkies28.K28R020.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134319 : Fin 149155) 39953
    Elkies28.K28R020.datum104.translatedRoot Elkies28.K28R020.datum105.translatedRoot Elkies28.K28R020.datum106.translatedRoot
    Elkies28.K28R020.datum104.exponent Elkies28.K28R020.datum105.exponent Elkies28.K28R020.datum106.exponent
    Elkies28.K28R020.datum104.root Elkies28.K28R020.datum105.root Elkies28.K28R020.datum106.root
    4119 4120 4121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum104 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum104 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum105 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum105 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum106 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum106 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134319) =
      [(4119, 2), (4120, 2), (4121, 2)])

/-- Fully split scalar CSR row 134320, above 40009. -/
theorem row_134320 : ordinaryPi (FullData.A.row (134320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40009) := ⟨Elkies28.K28R020.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134320 : Fin 149155) 40009
    Elkies28.K28R020.datum110.translatedRoot Elkies28.K28R020.datum111.translatedRoot Elkies28.K28R020.datum112.translatedRoot
    Elkies28.K28R020.datum110.exponent Elkies28.K28R020.datum111.exponent Elkies28.K28R020.datum112.exponent
    Elkies28.K28R020.datum110.root Elkies28.K28R020.datum111.root Elkies28.K28R020.datum112.root
    4125 4126 4127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum110 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum110 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum111 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum111 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum112 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum112 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134320) =
      [(4125, 2), (4126, 2), (4127, 2)])

/-- Fully split scalar CSR row 134321, above 40013. -/
theorem row_134321 : ordinaryPi (FullData.A.row (134321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40013) := ⟨Elkies28.K28R020.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134321 : Fin 149155) 40013
    Elkies28.K28R020.datum113.translatedRoot Elkies28.K28R020.datum114.translatedRoot Elkies28.K28R020.datum115.translatedRoot
    Elkies28.K28R020.datum113.exponent Elkies28.K28R020.datum114.exponent Elkies28.K28R020.datum115.exponent
    Elkies28.K28R020.datum113.root Elkies28.K28R020.datum114.root Elkies28.K28R020.datum115.root
    4128 4129 4130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum113 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum113 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum114 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum114 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum115 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum115 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134321) =
      [(4128, 2), (4129, 2), (4130, 2)])

/-- Fully split scalar CSR row 134322, above 40037. -/
theorem row_134322 : ordinaryPi (FullData.A.row (134322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40037) := ⟨Elkies28.K28R020.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134322 : Fin 149155) 40037
    Elkies28.K28R020.datum117.translatedRoot Elkies28.K28R020.datum118.translatedRoot Elkies28.K28R020.datum119.translatedRoot
    Elkies28.K28R020.datum117.exponent Elkies28.K28R020.datum118.exponent Elkies28.K28R020.datum119.exponent
    Elkies28.K28R020.datum117.root Elkies28.K28R020.datum118.root Elkies28.K28R020.datum119.root
    4132 4133 4134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum117 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum117 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum118 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum118 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum119 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum119 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134322) =
      [(4132, 2), (4133, 2), (4134, 2)])

/-- Fully split scalar CSR row 134323, above 40039. -/
theorem row_134323 : ordinaryPi (FullData.A.row (134323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40039) := ⟨Elkies28.K28R020.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134323 : Fin 149155) 40039
    Elkies28.K28R020.datum120.translatedRoot Elkies28.K28R020.datum121.translatedRoot Elkies28.K28R020.datum122.translatedRoot
    Elkies28.K28R020.datum120.exponent Elkies28.K28R020.datum121.exponent Elkies28.K28R020.datum122.exponent
    Elkies28.K28R020.datum120.root Elkies28.K28R020.datum121.root Elkies28.K28R020.datum122.root
    4135 4136 4137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum120 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum120 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum121 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum121 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum122 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum122 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134323) =
      [(4135, 2), (4136, 2), (4137, 2)])

/-- Fully split scalar CSR row 134324, above 40153. -/
theorem row_134324 : ordinaryPi (FullData.A.row (134324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40153) := ⟨Elkies28.K28R020.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134324 : Fin 149155) 40153
    Elkies28.K28R020.datum130.translatedRoot Elkies28.K28R020.datum131.translatedRoot Elkies28.K28R020.datum132.translatedRoot
    Elkies28.K28R020.datum130.exponent Elkies28.K28R020.datum131.exponent Elkies28.K28R020.datum132.exponent
    Elkies28.K28R020.datum130.root Elkies28.K28R020.datum131.root Elkies28.K28R020.datum132.root
    4145 4146 4147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum130 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum130 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum131 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum131 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum132 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum132 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134324) =
      [(4145, 2), (4146, 2), (4147, 2)])

/-- Fully split scalar CSR row 134325, above 40169. -/
theorem row_134325 : ordinaryPi (FullData.A.row (134325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40169) := ⟨Elkies28.K28R020.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134325 : Fin 149155) 40169
    Elkies28.K28R020.datum134.translatedRoot Elkies28.K28R020.datum135.translatedRoot Elkies28.K28R020.datum136.translatedRoot
    Elkies28.K28R020.datum134.exponent Elkies28.K28R020.datum135.exponent Elkies28.K28R020.datum136.exponent
    Elkies28.K28R020.datum134.root Elkies28.K28R020.datum135.root Elkies28.K28R020.datum136.root
    4149 4150 4151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum134 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum134 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum135 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum135 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum136 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum136 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134325) =
      [(4149, 2), (4150, 2), (4151, 2)])

/-- Fully split scalar CSR row 134326, above 40189. -/
theorem row_134326 : ordinaryPi (FullData.A.row (134326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40189) := ⟨Elkies28.K28R020.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134326 : Fin 149155) 40189
    Elkies28.K28R020.datum138.translatedRoot Elkies28.K28R020.datum139.translatedRoot Elkies28.K28R020.datum140.translatedRoot
    Elkies28.K28R020.datum138.exponent Elkies28.K28R020.datum139.exponent Elkies28.K28R020.datum140.exponent
    Elkies28.K28R020.datum138.root Elkies28.K28R020.datum139.root Elkies28.K28R020.datum140.root
    4153 4154 4155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum138 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum138 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum139 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum139 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum140 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum140 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134326) =
      [(4153, 2), (4154, 2), (4155, 2)])

/-- Fully split scalar CSR row 134327, above 40289. -/
theorem row_134327 : ordinaryPi (FullData.A.row (134327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40289) := ⟨Elkies28.K28R020.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134327 : Fin 149155) 40289
    Elkies28.K28R020.datum143.translatedRoot Elkies28.K28R020.datum144.translatedRoot Elkies28.K28R020.datum145.translatedRoot
    Elkies28.K28R020.datum143.exponent Elkies28.K28R020.datum144.exponent Elkies28.K28R020.datum145.exponent
    Elkies28.K28R020.datum143.root Elkies28.K28R020.datum144.root Elkies28.K28R020.datum145.root
    4158 4159 4160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum143 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum143 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum144 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum144 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum145 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum145 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134327) =
      [(4158, 2), (4159, 2), (4160, 2)])

/-- Fully split scalar CSR row 134328, above 40351. -/
theorem row_134328 : ordinaryPi (FullData.A.row (134328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40351) := ⟨Elkies28.K28R020.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134328 : Fin 149155) 40351
    Elkies28.K28R020.datum147.translatedRoot Elkies28.K28R020.datum148.translatedRoot Elkies28.K28R020.datum149.translatedRoot
    Elkies28.K28R020.datum147.exponent Elkies28.K28R020.datum148.exponent Elkies28.K28R020.datum149.exponent
    Elkies28.K28R020.datum147.root Elkies28.K28R020.datum148.root Elkies28.K28R020.datum149.root
    4162 4163 4164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum147 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum147 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum148 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum148 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum149 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum149 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134328) =
      [(4162, 2), (4163, 2), (4164, 2)])

/-- Fully split scalar CSR row 134329, above 40483. -/
theorem row_134329 : ordinaryPi (FullData.A.row (134329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40483) := ⟨Elkies28.K28R020.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134329 : Fin 149155) 40483
    Elkies28.K28R020.datum156.translatedRoot Elkies28.K28R020.datum157.translatedRoot Elkies28.K28R020.datum158.translatedRoot
    Elkies28.K28R020.datum156.exponent Elkies28.K28R020.datum157.exponent Elkies28.K28R020.datum158.exponent
    Elkies28.K28R020.datum156.root Elkies28.K28R020.datum157.root Elkies28.K28R020.datum158.root
    4171 4172 4173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum156 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum156 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum157 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum157 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum158 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum158 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134329) =
      [(4171, 2), (4172, 2), (4173, 2)])

/-- Fully split scalar CSR row 134330, above 40559. -/
theorem row_134330 : ordinaryPi (FullData.A.row (134330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40559) := ⟨Elkies28.K28R020.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134330 : Fin 149155) 40559
    Elkies28.K28R020.datum166.translatedRoot Elkies28.K28R020.datum167.translatedRoot Elkies28.K28R020.datum168.translatedRoot
    Elkies28.K28R020.datum166.exponent Elkies28.K28R020.datum167.exponent Elkies28.K28R020.datum168.exponent
    Elkies28.K28R020.datum166.root Elkies28.K28R020.datum167.root Elkies28.K28R020.datum168.root
    4181 4182 4183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum166 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum166 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum167 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum167 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum168 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum168 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134330) =
      [(4181, 2), (4182, 2), (4183, 2)])

/-- Fully split scalar CSR row 134331, above 40577. -/
theorem row_134331 : ordinaryPi (FullData.A.row (134331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40577) := ⟨Elkies28.K28R020.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134331 : Fin 149155) 40577
    Elkies28.K28R020.datum169.translatedRoot Elkies28.K28R020.datum170.translatedRoot Elkies28.K28R020.datum171.translatedRoot
    Elkies28.K28R020.datum169.exponent Elkies28.K28R020.datum170.exponent Elkies28.K28R020.datum171.exponent
    Elkies28.K28R020.datum169.root Elkies28.K28R020.datum170.root Elkies28.K28R020.datum171.root
    4184 4185 4186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum169 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum169 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum170 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum170 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum171 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum171 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134331) =
      [(4184, 2), (4185, 2), (4186, 2)])

/-- Fully split scalar CSR row 134332, above 40591. -/
theorem row_134332 : ordinaryPi (FullData.A.row (134332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40591) := ⟨Elkies28.K28R020.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134332 : Fin 149155) 40591
    Elkies28.K28R020.datum173.translatedRoot Elkies28.K28R020.datum174.translatedRoot Elkies28.K28R020.datum175.translatedRoot
    Elkies28.K28R020.datum173.exponent Elkies28.K28R020.datum174.exponent Elkies28.K28R020.datum175.exponent
    Elkies28.K28R020.datum173.root Elkies28.K28R020.datum174.root Elkies28.K28R020.datum175.root
    4188 4189 4190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum173 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum173 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum174 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum174 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum175 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum175 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134332) =
      [(4188, 2), (4189, 2), (4190, 2)])

/-- Fully split scalar CSR row 134333, above 40609. -/
theorem row_134333 : ordinaryPi (FullData.A.row (134333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40609) := ⟨Elkies28.K28R020.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134333 : Fin 149155) 40609
    Elkies28.K28R020.datum177.translatedRoot Elkies28.K28R020.datum178.translatedRoot Elkies28.K28R020.datum179.translatedRoot
    Elkies28.K28R020.datum177.exponent Elkies28.K28R020.datum178.exponent Elkies28.K28R020.datum179.exponent
    Elkies28.K28R020.datum177.root Elkies28.K28R020.datum178.root Elkies28.K28R020.datum179.root
    4192 4193 4194
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum177 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum177 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum178 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum178 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum179 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum179 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4194, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134333) =
      [(4192, 2), (4193, 2), (4194, 2)])

/-- Fully split scalar CSR row 134334, above 40627. -/
theorem row_134334 : ordinaryPi (FullData.A.row (134334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40627) := ⟨Elkies28.K28R020.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134334 : Fin 149155) 40627
    Elkies28.K28R020.datum180.translatedRoot Elkies28.K28R020.datum181.translatedRoot Elkies28.K28R020.datum182.translatedRoot
    Elkies28.K28R020.datum180.exponent Elkies28.K28R020.datum181.exponent Elkies28.K28R020.datum182.exponent
    Elkies28.K28R020.datum180.root Elkies28.K28R020.datum181.root Elkies28.K28R020.datum182.root
    4195 4196 4197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum180 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum180 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum181 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum181 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum182 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum182 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134334) =
      [(4195, 2), (4196, 2), (4197, 2)])

/-- Fully split scalar CSR row 134335, above 40639. -/
theorem row_134335 : ordinaryPi (FullData.A.row (134335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40639) := ⟨Elkies28.K28R020.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134335 : Fin 149155) 40639
    Elkies28.K28R020.datum184.translatedRoot Elkies28.K28R020.datum185.translatedRoot Elkies28.K28R020.datum186.translatedRoot
    Elkies28.K28R020.datum184.exponent Elkies28.K28R020.datum185.exponent Elkies28.K28R020.datum186.exponent
    Elkies28.K28R020.datum184.root Elkies28.K28R020.datum185.root Elkies28.K28R020.datum186.root
    4199 4200 4201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum184 ∈ Elkies28.K28C020.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum184 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum185 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum185 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum186 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum186 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134335) =
      [(4199, 2), (4200, 2), (4201, 2)])

/-- Fully split scalar CSR row 134336, above 40699. -/
theorem row_134336 : ordinaryPi (FullData.A.row (134336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40699) := ⟨Elkies28.K28R020.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134336 : Fin 149155) 40699
    Elkies28.K28R020.datum189.translatedRoot Elkies28.K28R020.datum190.translatedRoot Elkies28.K28R020.datum191.translatedRoot
    Elkies28.K28R020.datum189.exponent Elkies28.K28R020.datum190.exponent Elkies28.K28R020.datum191.exponent
    Elkies28.K28R020.datum189.root Elkies28.K28R020.datum190.root Elkies28.K28R020.datum191.root
    4204 4205 4206
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum189 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum189 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum190 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum190 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum191 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum191 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4206, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134336) =
      [(4204, 2), (4205, 2), (4206, 2)])

/-- Fully split scalar CSR row 134337, above 40853. -/
theorem row_134337 : ordinaryPi (FullData.A.row (134337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40853) := ⟨Elkies28.K28R020.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134337 : Fin 149155) 40853
    Elkies28.K28R020.datum195.translatedRoot Elkies28.K28R020.datum196.translatedRoot Elkies28.K28R020.datum197.translatedRoot
    Elkies28.K28R020.datum195.exponent Elkies28.K28R020.datum196.exponent Elkies28.K28R020.datum197.exponent
    Elkies28.K28R020.datum195.root Elkies28.K28R020.datum196.root Elkies28.K28R020.datum197.root
    4210 4211 4212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum195 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum195 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum196 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum196 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum197 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum197 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R020.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R020.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134337) =
      [(4210, 2), (4211, 2), (4212, 2)])

/-- Fully split scalar CSR row 134338, above 40933. -/
theorem row_134338 : ordinaryPi (FullData.A.row (134338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40933) := ⟨Elkies28.K28R021.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134338 : Fin 149155) 40933
    Elkies28.K28R021.datum002.translatedRoot Elkies28.K28R021.datum003.translatedRoot Elkies28.K28R021.datum004.translatedRoot
    Elkies28.K28R021.datum002.exponent Elkies28.K28R021.datum003.exponent Elkies28.K28R021.datum004.exponent
    Elkies28.K28R021.datum002.root Elkies28.K28R021.datum003.root Elkies28.K28R021.datum004.root
    4217 4218 4219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum002 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum002 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum003 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum003 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum004 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum004 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134338) =
      [(4217, 2), (4218, 2), (4219, 2)])

/-- Fully split scalar CSR row 134339, above 40961. -/
theorem row_134339 : ordinaryPi (FullData.A.row (134339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40961) := ⟨Elkies28.K28R021.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134339 : Fin 149155) 40961
    Elkies28.K28R021.datum006.translatedRoot Elkies28.K28R021.datum007.translatedRoot Elkies28.K28R021.datum008.translatedRoot
    Elkies28.K28R021.datum006.exponent Elkies28.K28R021.datum007.exponent Elkies28.K28R021.datum008.exponent
    Elkies28.K28R021.datum006.root Elkies28.K28R021.datum007.root Elkies28.K28R021.datum008.root
    4221 4222 4223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum006 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum006 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum007 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum007 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum008 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum008 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134339) =
      [(4221, 2), (4222, 2), (4223, 2)])

/-- Fully split scalar CSR row 134340, above 40973. -/
theorem row_134340 : ordinaryPi (FullData.A.row (134340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 40973) := ⟨Elkies28.K28R021.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134340 : Fin 149155) 40973
    Elkies28.K28R021.datum009.translatedRoot Elkies28.K28R021.datum010.translatedRoot Elkies28.K28R021.datum011.translatedRoot
    Elkies28.K28R021.datum009.exponent Elkies28.K28R021.datum010.exponent Elkies28.K28R021.datum011.exponent
    Elkies28.K28R021.datum009.root Elkies28.K28R021.datum010.root Elkies28.K28R021.datum011.root
    4224 4225 4226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum009 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum009 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum010 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum010 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum011 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum011 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134340) =
      [(4224, 2), (4225, 2), (4226, 2)])

/-- Fully split scalar CSR row 134341, above 41039. -/
theorem row_134341 : ordinaryPi (FullData.A.row (134341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41039) := ⟨Elkies28.K28R021.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134341 : Fin 149155) 41039
    Elkies28.K28R021.datum014.translatedRoot Elkies28.K28R021.datum015.translatedRoot Elkies28.K28R021.datum016.translatedRoot
    Elkies28.K28R021.datum014.exponent Elkies28.K28R021.datum015.exponent Elkies28.K28R021.datum016.exponent
    Elkies28.K28R021.datum014.root Elkies28.K28R021.datum015.root Elkies28.K28R021.datum016.root
    4229 4230 4231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum014 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum014 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum015 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum015 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum016 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum016 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134341) =
      [(4229, 2), (4230, 2), (4231, 2)])

/-- Fully split scalar CSR row 134342, above 41077. -/
theorem row_134342 : ordinaryPi (FullData.A.row (134342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41077) := ⟨Elkies28.K28R021.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134342 : Fin 149155) 41077
    Elkies28.K28R021.datum020.translatedRoot Elkies28.K28R021.datum021.translatedRoot Elkies28.K28R021.datum022.translatedRoot
    Elkies28.K28R021.datum020.exponent Elkies28.K28R021.datum021.exponent Elkies28.K28R021.datum022.exponent
    Elkies28.K28R021.datum020.root Elkies28.K28R021.datum021.root Elkies28.K28R021.datum022.root
    4235 4236 4237
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum020 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum020 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum021 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum021 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum022 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum022 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4237, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134342) =
      [(4235, 2), (4236, 2), (4237, 2)])

/-- Fully split scalar CSR row 134343, above 41141. -/
theorem row_134343 : ordinaryPi (FullData.A.row (134343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41141) := ⟨Elkies28.K28R021.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134343 : Fin 149155) 41141
    Elkies28.K28R021.datum026.translatedRoot Elkies28.K28R021.datum027.translatedRoot Elkies28.K28R021.datum028.translatedRoot
    Elkies28.K28R021.datum026.exponent Elkies28.K28R021.datum027.exponent Elkies28.K28R021.datum028.exponent
    Elkies28.K28R021.datum026.root Elkies28.K28R021.datum027.root Elkies28.K28R021.datum028.root
    4241 4242 4243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum026 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum026 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum027 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum027 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum028 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum028 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134343) =
      [(4241, 2), (4242, 2), (4243, 2)])

/-- Fully split scalar CSR row 134344, above 41143. -/
theorem row_134344 : ordinaryPi (FullData.A.row (134344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 41143) := ⟨Elkies28.K28R021.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134344 : Fin 149155) 41143
    Elkies28.K28R021.datum029.translatedRoot Elkies28.K28R021.datum030.translatedRoot Elkies28.K28R021.datum031.translatedRoot
    Elkies28.K28R021.datum029.exponent Elkies28.K28R021.datum030.exponent Elkies28.K28R021.datum031.exponent
    Elkies28.K28R021.datum029.root Elkies28.K28R021.datum030.root Elkies28.K28R021.datum031.root
    4244 4245 4246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum029 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum029 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum030 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum030 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum031 ∈ Elkies28.K28C021.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum031 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R021.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R021.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨4246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134344) =
      [(4244, 2), (4245, 2), (4246, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
