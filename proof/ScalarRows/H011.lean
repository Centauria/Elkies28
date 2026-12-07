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
/-- Fully split scalar CSR row 134746, above 67399. -/
theorem row_134746 : ordinaryPi (FullData.A.row (134746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67399) := ⟨Elkies28.K28R033.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134746 : Fin 149155) 67399
    Elkies28.K28R033.datum042.translatedRoot Elkies28.K28R033.datum043.translatedRoot Elkies28.K28R033.datum044.translatedRoot
    Elkies28.K28R033.datum042.exponent Elkies28.K28R033.datum043.exponent Elkies28.K28R033.datum044.exponent
    Elkies28.K28R033.datum042.root Elkies28.K28R033.datum043.root Elkies28.K28R033.datum044.root
    6659 6660 6661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum042 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum042 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum043 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum043 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum044 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum044 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134746) =
      [(6659, 2), (6660, 2), (6661, 2)])

/-- Fully split scalar CSR row 134747, above 67409. -/
theorem row_134747 : ordinaryPi (FullData.A.row (134747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67409) := ⟨Elkies28.K28R033.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134747 : Fin 149155) 67409
    Elkies28.K28R033.datum045.translatedRoot Elkies28.K28R033.datum046.translatedRoot Elkies28.K28R033.datum047.translatedRoot
    Elkies28.K28R033.datum045.exponent Elkies28.K28R033.datum046.exponent Elkies28.K28R033.datum047.exponent
    Elkies28.K28R033.datum045.root Elkies28.K28R033.datum046.root Elkies28.K28R033.datum047.root
    6662 6663 6664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum045 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum045 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum046 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum046 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum047 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum047 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134747) =
      [(6662, 2), (6663, 2), (6664, 2)])

/-- Fully split scalar CSR row 134748, above 67477. -/
theorem row_134748 : ordinaryPi (FullData.A.row (134748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67477) := ⟨Elkies28.K28R033.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134748 : Fin 149155) 67477
    Elkies28.K28R033.datum051.translatedRoot Elkies28.K28R033.datum052.translatedRoot Elkies28.K28R033.datum053.translatedRoot
    Elkies28.K28R033.datum051.exponent Elkies28.K28R033.datum052.exponent Elkies28.K28R033.datum053.exponent
    Elkies28.K28R033.datum051.root Elkies28.K28R033.datum052.root Elkies28.K28R033.datum053.root
    6668 6669 6670
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum051 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum051 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum052 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum052 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum053 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum053 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6670, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134748) =
      [(6668, 2), (6669, 2), (6670, 2)])

/-- Fully split scalar CSR row 134749, above 67489. -/
theorem row_134749 : ordinaryPi (FullData.A.row (134749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67489) := ⟨Elkies28.K28R033.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134749 : Fin 149155) 67489
    Elkies28.K28R033.datum055.translatedRoot Elkies28.K28R033.datum056.translatedRoot Elkies28.K28R033.datum057.translatedRoot
    Elkies28.K28R033.datum055.exponent Elkies28.K28R033.datum056.exponent Elkies28.K28R033.datum057.exponent
    Elkies28.K28R033.datum055.root Elkies28.K28R033.datum056.root Elkies28.K28R033.datum057.root
    6672 6673 6674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum055 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum055 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum056 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum056 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum057 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum057 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134749) =
      [(6672, 2), (6673, 2), (6674, 2)])

/-- Fully split scalar CSR row 134750, above 67547. -/
theorem row_134750 : ordinaryPi (FullData.A.row (134750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67547) := ⟨Elkies28.K28R033.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134750 : Fin 149155) 67547
    Elkies28.K28R033.datum063.translatedRoot Elkies28.K28R033.datum064.translatedRoot Elkies28.K28R033.datum065.translatedRoot
    Elkies28.K28R033.datum063.exponent Elkies28.K28R033.datum064.exponent Elkies28.K28R033.datum065.exponent
    Elkies28.K28R033.datum063.root Elkies28.K28R033.datum064.root Elkies28.K28R033.datum065.root
    6680 6681 6682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum063 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum063 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum064 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum064 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum065 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum065 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134750) =
      [(6680, 2), (6681, 2), (6682, 2)])

/-- Fully split scalar CSR row 134751, above 67567. -/
theorem row_134751 : ordinaryPi (FullData.A.row (134751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67567) := ⟨Elkies28.K28R033.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134751 : Fin 149155) 67567
    Elkies28.K28R033.datum067.translatedRoot Elkies28.K28R033.datum068.translatedRoot Elkies28.K28R033.datum069.translatedRoot
    Elkies28.K28R033.datum067.exponent Elkies28.K28R033.datum068.exponent Elkies28.K28R033.datum069.exponent
    Elkies28.K28R033.datum067.root Elkies28.K28R033.datum068.root Elkies28.K28R033.datum069.root
    6684 6685 6686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum067 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum067 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum068 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum068 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum069 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum069 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134751) =
      [(6684, 2), (6685, 2), (6686, 2)])

/-- Fully split scalar CSR row 134752, above 67589. -/
theorem row_134752 : ordinaryPi (FullData.A.row (134752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67589) := ⟨Elkies28.K28R033.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134752 : Fin 149155) 67589
    Elkies28.K28R033.datum071.translatedRoot Elkies28.K28R033.datum072.translatedRoot Elkies28.K28R033.datum073.translatedRoot
    Elkies28.K28R033.datum071.exponent Elkies28.K28R033.datum072.exponent Elkies28.K28R033.datum073.exponent
    Elkies28.K28R033.datum071.root Elkies28.K28R033.datum072.root Elkies28.K28R033.datum073.root
    6688 6689 6690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum071 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum071 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum072 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum072 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum073 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum073 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134752) =
      [(6688, 2), (6689, 2), (6690, 2)])

/-- Fully split scalar CSR row 134753, above 67783. -/
theorem row_134753 : ordinaryPi (FullData.A.row (134753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67783) := ⟨Elkies28.K28R033.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134753 : Fin 149155) 67783
    Elkies28.K28R033.datum084.translatedRoot Elkies28.K28R033.datum085.translatedRoot Elkies28.K28R033.datum086.translatedRoot
    Elkies28.K28R033.datum084.exponent Elkies28.K28R033.datum085.exponent Elkies28.K28R033.datum086.exponent
    Elkies28.K28R033.datum084.root Elkies28.K28R033.datum085.root Elkies28.K28R033.datum086.root
    6701 6702 6703
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum084 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum084 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum085 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum085 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum086 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum086 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6703, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134753) =
      [(6701, 2), (6702, 2), (6703, 2)])

/-- Fully split scalar CSR row 134754, above 67807. -/
theorem row_134754 : ordinaryPi (FullData.A.row (134754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67807) := ⟨Elkies28.K28R033.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134754 : Fin 149155) 67807
    Elkies28.K28R033.datum087.translatedRoot Elkies28.K28R033.datum088.translatedRoot Elkies28.K28R033.datum089.translatedRoot
    Elkies28.K28R033.datum087.exponent Elkies28.K28R033.datum088.exponent Elkies28.K28R033.datum089.exponent
    Elkies28.K28R033.datum087.root Elkies28.K28R033.datum088.root Elkies28.K28R033.datum089.root
    6704 6705 6706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum087 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum087 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum088 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum088 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum089 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum089 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134754) =
      [(6704, 2), (6705, 2), (6706, 2)])

/-- Fully split scalar CSR row 134755, above 67927. -/
theorem row_134755 : ordinaryPi (FullData.A.row (134755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67927) := ⟨Elkies28.K28R033.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134755 : Fin 149155) 67927
    Elkies28.K28R033.datum094.translatedRoot Elkies28.K28R033.datum095.translatedRoot Elkies28.K28R033.datum096.translatedRoot
    Elkies28.K28R033.datum094.exponent Elkies28.K28R033.datum095.exponent Elkies28.K28R033.datum096.exponent
    Elkies28.K28R033.datum094.root Elkies28.K28R033.datum095.root Elkies28.K28R033.datum096.root
    6711 6712 6713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum094 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum094 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum095 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum095 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum096 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum096 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134755) =
      [(6711, 2), (6712, 2), (6713, 2)])

/-- Fully split scalar CSR row 134756, above 67939. -/
theorem row_134756 : ordinaryPi (FullData.A.row (134756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67939) := ⟨Elkies28.K28R033.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134756 : Fin 149155) 67939
    Elkies28.K28R033.datum099.translatedRoot Elkies28.K28R033.datum100.translatedRoot Elkies28.K28R033.datum101.translatedRoot
    Elkies28.K28R033.datum099.exponent Elkies28.K28R033.datum100.exponent Elkies28.K28R033.datum101.exponent
    Elkies28.K28R033.datum099.root Elkies28.K28R033.datum100.root Elkies28.K28R033.datum101.root
    6716 6717 6718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum099 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum099 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum100 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum100 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum101 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum101 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134756) =
      [(6716, 2), (6717, 2), (6718, 2)])

/-- Fully split scalar CSR row 134757, above 67957. -/
theorem row_134757 : ordinaryPi (FullData.A.row (134757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67957) := ⟨Elkies28.K28R033.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134757 : Fin 149155) 67957
    Elkies28.K28R033.datum103.translatedRoot Elkies28.K28R033.datum104.translatedRoot Elkies28.K28R033.datum105.translatedRoot
    Elkies28.K28R033.datum103.exponent Elkies28.K28R033.datum104.exponent Elkies28.K28R033.datum105.exponent
    Elkies28.K28R033.datum103.root Elkies28.K28R033.datum104.root Elkies28.K28R033.datum105.root
    6720 6721 6722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum103 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum103 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum104 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum104 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum105 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum105 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134757) =
      [(6720, 2), (6721, 2), (6722, 2)])

/-- Fully split scalar CSR row 134758, above 67993. -/
theorem row_134758 : ordinaryPi (FullData.A.row (134758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 67993) := ⟨Elkies28.K28R033.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134758 : Fin 149155) 67993
    Elkies28.K28R033.datum109.translatedRoot Elkies28.K28R033.datum110.translatedRoot Elkies28.K28R033.datum111.translatedRoot
    Elkies28.K28R033.datum109.exponent Elkies28.K28R033.datum110.exponent Elkies28.K28R033.datum111.exponent
    Elkies28.K28R033.datum109.root Elkies28.K28R033.datum110.root Elkies28.K28R033.datum111.root
    6726 6727 6728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum109 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum109 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum110 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum110 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum111 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum111 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134758) =
      [(6726, 2), (6727, 2), (6728, 2)])

/-- Fully split scalar CSR row 134759, above 68099. -/
theorem row_134759 : ordinaryPi (FullData.A.row (134759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68099) := ⟨Elkies28.K28R033.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134759 : Fin 149155) 68099
    Elkies28.K28R033.datum117.translatedRoot Elkies28.K28R033.datum118.translatedRoot Elkies28.K28R033.datum119.translatedRoot
    Elkies28.K28R033.datum117.exponent Elkies28.K28R033.datum118.exponent Elkies28.K28R033.datum119.exponent
    Elkies28.K28R033.datum117.root Elkies28.K28R033.datum118.root Elkies28.K28R033.datum119.root
    6734 6735 6736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum117 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum117 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum118 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum118 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum119 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum119 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134759) =
      [(6734, 2), (6735, 2), (6736, 2)])

/-- Fully split scalar CSR row 134760, above 68141. -/
theorem row_134760 : ordinaryPi (FullData.A.row (134760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68141) := ⟨Elkies28.K28R033.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134760 : Fin 149155) 68141
    Elkies28.K28R033.datum121.translatedRoot Elkies28.K28R033.datum122.translatedRoot Elkies28.K28R033.datum123.translatedRoot
    Elkies28.K28R033.datum121.exponent Elkies28.K28R033.datum122.exponent Elkies28.K28R033.datum123.exponent
    Elkies28.K28R033.datum121.root Elkies28.K28R033.datum122.root Elkies28.K28R033.datum123.root
    6738 6739 6740
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum121 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum121 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum122 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum122 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum123 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum123 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6740, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134760) =
      [(6738, 2), (6739, 2), (6740, 2)])

/-- Fully split scalar CSR row 134761, above 68161. -/
theorem row_134761 : ordinaryPi (FullData.A.row (134761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68161) := ⟨Elkies28.K28R033.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134761 : Fin 149155) 68161
    Elkies28.K28R033.datum125.translatedRoot Elkies28.K28R033.datum126.translatedRoot Elkies28.K28R033.datum127.translatedRoot
    Elkies28.K28R033.datum125.exponent Elkies28.K28R033.datum126.exponent Elkies28.K28R033.datum127.exponent
    Elkies28.K28R033.datum125.root Elkies28.K28R033.datum126.root Elkies28.K28R033.datum127.root
    6742 6743 6744
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum125 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum125 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum126 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum126 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum127 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum127 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6744, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134761) =
      [(6742, 2), (6743, 2), (6744, 2)])

/-- Fully split scalar CSR row 134762, above 68227. -/
theorem row_134762 : ordinaryPi (FullData.A.row (134762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68227) := ⟨Elkies28.K28R033.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134762 : Fin 149155) 68227
    Elkies28.K28R033.datum131.translatedRoot Elkies28.K28R033.datum132.translatedRoot Elkies28.K28R033.datum133.translatedRoot
    Elkies28.K28R033.datum131.exponent Elkies28.K28R033.datum132.exponent Elkies28.K28R033.datum133.exponent
    Elkies28.K28R033.datum131.root Elkies28.K28R033.datum132.root Elkies28.K28R033.datum133.root
    6748 6749 6750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum131 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum131 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum132 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum132 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum133 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum133 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134762) =
      [(6748, 2), (6749, 2), (6750, 2)])

/-- Fully split scalar CSR row 134763, above 68261. -/
theorem row_134763 : ordinaryPi (FullData.A.row (134763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68261) := ⟨Elkies28.K28R033.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134763 : Fin 149155) 68261
    Elkies28.K28R033.datum135.translatedRoot Elkies28.K28R033.datum136.translatedRoot Elkies28.K28R033.datum137.translatedRoot
    Elkies28.K28R033.datum135.exponent Elkies28.K28R033.datum136.exponent Elkies28.K28R033.datum137.exponent
    Elkies28.K28R033.datum135.root Elkies28.K28R033.datum136.root Elkies28.K28R033.datum137.root
    6752 6753 6754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum135 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum135 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum136 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum136 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum137 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum137 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134763) =
      [(6752, 2), (6753, 2), (6754, 2)])

/-- Fully split scalar CSR row 134764, above 68281. -/
theorem row_134764 : ordinaryPi (FullData.A.row (134764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68281) := ⟨Elkies28.K28R033.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134764 : Fin 149155) 68281
    Elkies28.K28R033.datum139.translatedRoot Elkies28.K28R033.datum140.translatedRoot Elkies28.K28R033.datum141.translatedRoot
    Elkies28.K28R033.datum139.exponent Elkies28.K28R033.datum140.exponent Elkies28.K28R033.datum141.exponent
    Elkies28.K28R033.datum139.root Elkies28.K28R033.datum140.root Elkies28.K28R033.datum141.root
    6756 6757 6758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum139 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum139 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum140 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum140 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum141 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum141 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134764) =
      [(6756, 2), (6757, 2), (6758, 2)])

/-- Fully split scalar CSR row 134765, above 68399. -/
theorem row_134765 : ordinaryPi (FullData.A.row (134765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68399) := ⟨Elkies28.K28R033.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134765 : Fin 149155) 68399
    Elkies28.K28R033.datum144.translatedRoot Elkies28.K28R033.datum145.translatedRoot Elkies28.K28R033.datum146.translatedRoot
    Elkies28.K28R033.datum144.exponent Elkies28.K28R033.datum145.exponent Elkies28.K28R033.datum146.exponent
    Elkies28.K28R033.datum144.root Elkies28.K28R033.datum145.root Elkies28.K28R033.datum146.root
    6761 6762 6763
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum144 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum144 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum145 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum145 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum146 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum146 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6763, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134765) =
      [(6761, 2), (6762, 2), (6763, 2)])

/-- Fully split scalar CSR row 134766, above 68543. -/
theorem row_134766 : ordinaryPi (FullData.A.row (134766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68543) := ⟨Elkies28.K28R033.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134766 : Fin 149155) 68543
    Elkies28.K28R033.datum155.translatedRoot Elkies28.K28R033.datum156.translatedRoot Elkies28.K28R033.datum157.translatedRoot
    Elkies28.K28R033.datum155.exponent Elkies28.K28R033.datum156.exponent Elkies28.K28R033.datum157.exponent
    Elkies28.K28R033.datum155.root Elkies28.K28R033.datum156.root Elkies28.K28R033.datum157.root
    6772 6773 6774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum155 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum155 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum156 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum156 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum157 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum157 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134766) =
      [(6772, 2), (6773, 2), (6774, 2)])

/-- Fully split scalar CSR row 134767, above 68597. -/
theorem row_134767 : ordinaryPi (FullData.A.row (134767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68597) := ⟨Elkies28.K28R033.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134767 : Fin 149155) 68597
    Elkies28.K28R033.datum159.translatedRoot Elkies28.K28R033.datum160.translatedRoot Elkies28.K28R033.datum161.translatedRoot
    Elkies28.K28R033.datum159.exponent Elkies28.K28R033.datum160.exponent Elkies28.K28R033.datum161.exponent
    Elkies28.K28R033.datum159.root Elkies28.K28R033.datum160.root Elkies28.K28R033.datum161.root
    6776 6777 6778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum159 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum159 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum160 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum160 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum161 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum161 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134767) =
      [(6776, 2), (6777, 2), (6778, 2)])

/-- Fully split scalar CSR row 134768, above 68659. -/
theorem row_134768 : ordinaryPi (FullData.A.row (134768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68659) := ⟨Elkies28.K28R033.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134768 : Fin 149155) 68659
    Elkies28.K28R033.datum163.translatedRoot Elkies28.K28R033.datum164.translatedRoot Elkies28.K28R033.datum165.translatedRoot
    Elkies28.K28R033.datum163.exponent Elkies28.K28R033.datum164.exponent Elkies28.K28R033.datum165.exponent
    Elkies28.K28R033.datum163.root Elkies28.K28R033.datum164.root Elkies28.K28R033.datum165.root
    6780 6781 6782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum163 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum163 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum164 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum164 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum165 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum165 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134768) =
      [(6780, 2), (6781, 2), (6782, 2)])

/-- Fully split scalar CSR row 134769, above 68737. -/
theorem row_134769 : ordinaryPi (FullData.A.row (134769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68737) := ⟨Elkies28.K28R033.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134769 : Fin 149155) 68737
    Elkies28.K28R033.datum171.translatedRoot Elkies28.K28R033.datum172.translatedRoot Elkies28.K28R033.datum173.translatedRoot
    Elkies28.K28R033.datum171.exponent Elkies28.K28R033.datum172.exponent Elkies28.K28R033.datum173.exponent
    Elkies28.K28R033.datum171.root Elkies28.K28R033.datum172.root Elkies28.K28R033.datum173.root
    6788 6789 6790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum171 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum171 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum172 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum172 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum173 ∈ Elkies28.K28C033.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum173 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134769) =
      [(6788, 2), (6789, 2), (6790, 2)])

/-- Fully split scalar CSR row 134770, above 68903. -/
theorem row_134770 : ordinaryPi (FullData.A.row (134770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68903) := ⟨Elkies28.K28R033.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134770 : Fin 149155) 68903
    Elkies28.K28R033.datum183.translatedRoot Elkies28.K28R033.datum184.translatedRoot Elkies28.K28R033.datum185.translatedRoot
    Elkies28.K28R033.datum183.exponent Elkies28.K28R033.datum184.exponent Elkies28.K28R033.datum185.exponent
    Elkies28.K28R033.datum183.root Elkies28.K28R033.datum184.root Elkies28.K28R033.datum185.root
    6800 6801 6802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum183 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum183 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum184 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum184 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum185 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum185 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134770) =
      [(6800, 2), (6801, 2), (6802, 2)])

/-- Fully split scalar CSR row 134771, above 68947. -/
theorem row_134771 : ordinaryPi (FullData.A.row (134771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 68947) := ⟨Elkies28.K28R033.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134771 : Fin 149155) 68947
    Elkies28.K28R033.datum188.translatedRoot Elkies28.K28R033.datum189.translatedRoot Elkies28.K28R033.datum190.translatedRoot
    Elkies28.K28R033.datum188.exponent Elkies28.K28R033.datum189.exponent Elkies28.K28R033.datum190.exponent
    Elkies28.K28R033.datum188.root Elkies28.K28R033.datum189.root Elkies28.K28R033.datum190.root
    6805 6806 6807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum188 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum188 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum189 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum189 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum190 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum190 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134771) =
      [(6805, 2), (6806, 2), (6807, 2)])

/-- Fully split scalar CSR row 134772, above 69061. -/
theorem row_134772 : ordinaryPi (FullData.A.row (134772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69061) := ⟨Elkies28.K28R033.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134772 : Fin 149155) 69061
    Elkies28.K28R033.datum196.translatedRoot Elkies28.K28R033.datum197.translatedRoot Elkies28.K28R033.datum198.translatedRoot
    Elkies28.K28R033.datum196.exponent Elkies28.K28R033.datum197.exponent Elkies28.K28R033.datum198.exponent
    Elkies28.K28R033.datum196.root Elkies28.K28R033.datum197.root Elkies28.K28R033.datum198.root
    6813 6814 6815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum196 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum196 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum197 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum197 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum198 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum198 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R033.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134772) =
      [(6813, 2), (6814, 2), (6815, 2)])

/-- Fully split scalar CSR row 134773, above 69151. -/
theorem row_134773 : ordinaryPi (FullData.A.row (134773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69151) := ⟨Elkies28.K28R034.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134773 : Fin 149155) 69151
    Elkies28.K28R034.datum004.translatedRoot Elkies28.K28R034.datum005.translatedRoot Elkies28.K28R034.datum006.translatedRoot
    Elkies28.K28R034.datum004.exponent Elkies28.K28R034.datum005.exponent Elkies28.K28R034.datum006.exponent
    Elkies28.K28R034.datum004.root Elkies28.K28R034.datum005.root Elkies28.K28R034.datum006.root
    6821 6822 6823
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum004 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum004 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum005 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum005 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum006 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum006 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6823, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134773) =
      [(6821, 2), (6822, 2), (6823, 2)])

/-- Fully split scalar CSR row 134774, above 69263. -/
theorem row_134774 : ordinaryPi (FullData.A.row (134774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69263) := ⟨Elkies28.K28R034.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134774 : Fin 149155) 69263
    Elkies28.K28R034.datum015.translatedRoot Elkies28.K28R034.datum016.translatedRoot Elkies28.K28R034.datum017.translatedRoot
    Elkies28.K28R034.datum015.exponent Elkies28.K28R034.datum016.exponent Elkies28.K28R034.datum017.exponent
    Elkies28.K28R034.datum015.root Elkies28.K28R034.datum016.root Elkies28.K28R034.datum017.root
    6832 6833 6834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum015 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum015 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum016 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum016 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum017 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum017 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134774) =
      [(6832, 2), (6833, 2), (6834, 2)])

/-- Fully split scalar CSR row 134775, above 69313. -/
theorem row_134775 : ordinaryPi (FullData.A.row (134775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69313) := ⟨Elkies28.K28R034.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134775 : Fin 149155) 69313
    Elkies28.K28R034.datum018.translatedRoot Elkies28.K28R034.datum019.translatedRoot Elkies28.K28R034.datum020.translatedRoot
    Elkies28.K28R034.datum018.exponent Elkies28.K28R034.datum019.exponent Elkies28.K28R034.datum020.exponent
    Elkies28.K28R034.datum018.root Elkies28.K28R034.datum019.root Elkies28.K28R034.datum020.root
    6835 6836 6837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum018 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum018 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum019 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum019 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum020 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum020 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134775) =
      [(6835, 2), (6836, 2), (6837, 2)])

/-- Fully split scalar CSR row 134776, above 69379. -/
theorem row_134776 : ordinaryPi (FullData.A.row (134776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69379) := ⟨Elkies28.K28R034.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134776 : Fin 149155) 69379
    Elkies28.K28R034.datum025.translatedRoot Elkies28.K28R034.datum026.translatedRoot Elkies28.K28R034.datum027.translatedRoot
    Elkies28.K28R034.datum025.exponent Elkies28.K28R034.datum026.exponent Elkies28.K28R034.datum027.exponent
    Elkies28.K28R034.datum025.root Elkies28.K28R034.datum026.root Elkies28.K28R034.datum027.root
    6842 6843 6844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum025 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum025 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum026 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum026 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum027 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum027 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134776) =
      [(6842, 2), (6843, 2), (6844, 2)])

/-- Fully split scalar CSR row 134777, above 69383. -/
theorem row_134777 : ordinaryPi (FullData.A.row (134777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69383) := ⟨Elkies28.K28R034.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134777 : Fin 149155) 69383
    Elkies28.K28R034.datum028.translatedRoot Elkies28.K28R034.datum029.translatedRoot Elkies28.K28R034.datum030.translatedRoot
    Elkies28.K28R034.datum028.exponent Elkies28.K28R034.datum029.exponent Elkies28.K28R034.datum030.exponent
    Elkies28.K28R034.datum028.root Elkies28.K28R034.datum029.root Elkies28.K28R034.datum030.root
    6845 6846 6847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum028 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum028 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum029 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum029 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum030 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum030 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134777) =
      [(6845, 2), (6846, 2), (6847, 2)])

/-- Fully split scalar CSR row 134778, above 69427. -/
theorem row_134778 : ordinaryPi (FullData.A.row (134778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69427) := ⟨Elkies28.K28R034.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134778 : Fin 149155) 69427
    Elkies28.K28R034.datum033.translatedRoot Elkies28.K28R034.datum034.translatedRoot Elkies28.K28R034.datum035.translatedRoot
    Elkies28.K28R034.datum033.exponent Elkies28.K28R034.datum034.exponent Elkies28.K28R034.datum035.exponent
    Elkies28.K28R034.datum033.root Elkies28.K28R034.datum034.root Elkies28.K28R034.datum035.root
    6850 6851 6852
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum033 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum033 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum034 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum034 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum035 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum035 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6852, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134778) =
      [(6850, 2), (6851, 2), (6852, 2)])

/-- Fully split scalar CSR row 134779, above 69439. -/
theorem row_134779 : ordinaryPi (FullData.A.row (134779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69439) := ⟨Elkies28.K28R034.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134779 : Fin 149155) 69439
    Elkies28.K28R034.datum037.translatedRoot Elkies28.K28R034.datum038.translatedRoot Elkies28.K28R034.datum039.translatedRoot
    Elkies28.K28R034.datum037.exponent Elkies28.K28R034.datum038.exponent Elkies28.K28R034.datum039.exponent
    Elkies28.K28R034.datum037.root Elkies28.K28R034.datum038.root Elkies28.K28R034.datum039.root
    6854 6855 6856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum037 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum037 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum038 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum038 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum039 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum039 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134779) =
      [(6854, 2), (6855, 2), (6856, 2)])

/-- Fully split scalar CSR row 134780, above 69463. -/
theorem row_134780 : ordinaryPi (FullData.A.row (134780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69463) := ⟨Elkies28.K28R034.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134780 : Fin 149155) 69463
    Elkies28.K28R034.datum041.translatedRoot Elkies28.K28R034.datum042.translatedRoot Elkies28.K28R034.datum043.translatedRoot
    Elkies28.K28R034.datum041.exponent Elkies28.K28R034.datum042.exponent Elkies28.K28R034.datum043.exponent
    Elkies28.K28R034.datum041.root Elkies28.K28R034.datum042.root Elkies28.K28R034.datum043.root
    6858 6859 6860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum041 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum041 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum042 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum042 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum043 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum043 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134780) =
      [(6858, 2), (6859, 2), (6860, 2)])

/-- Fully split scalar CSR row 134781, above 69473. -/
theorem row_134781 : ordinaryPi (FullData.A.row (134781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69473) := ⟨Elkies28.K28R034.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134781 : Fin 149155) 69473
    Elkies28.K28R034.datum045.translatedRoot Elkies28.K28R034.datum046.translatedRoot Elkies28.K28R034.datum047.translatedRoot
    Elkies28.K28R034.datum045.exponent Elkies28.K28R034.datum046.exponent Elkies28.K28R034.datum047.exponent
    Elkies28.K28R034.datum045.root Elkies28.K28R034.datum046.root Elkies28.K28R034.datum047.root
    6862 6863 6864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum045 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum045 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum046 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum046 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum047 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum047 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134781) =
      [(6862, 2), (6863, 2), (6864, 2)])

/-- Fully split scalar CSR row 134782, above 69481. -/
theorem row_134782 : ordinaryPi (FullData.A.row (134782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69481) := ⟨Elkies28.K28R034.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134782 : Fin 149155) 69481
    Elkies28.K28R034.datum048.translatedRoot Elkies28.K28R034.datum049.translatedRoot Elkies28.K28R034.datum050.translatedRoot
    Elkies28.K28R034.datum048.exponent Elkies28.K28R034.datum049.exponent Elkies28.K28R034.datum050.exponent
    Elkies28.K28R034.datum048.root Elkies28.K28R034.datum049.root Elkies28.K28R034.datum050.root
    6865 6866 6867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum048 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum048 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum049 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum049 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum050 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum050 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134782) =
      [(6865, 2), (6866, 2), (6867, 2)])

/-- Fully split scalar CSR row 134783, above 69557. -/
theorem row_134783 : ordinaryPi (FullData.A.row (134783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69557) := ⟨Elkies28.K28R034.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134783 : Fin 149155) 69557
    Elkies28.K28R034.datum054.translatedRoot Elkies28.K28R034.datum055.translatedRoot Elkies28.K28R034.datum056.translatedRoot
    Elkies28.K28R034.datum054.exponent Elkies28.K28R034.datum055.exponent Elkies28.K28R034.datum056.exponent
    Elkies28.K28R034.datum054.root Elkies28.K28R034.datum055.root Elkies28.K28R034.datum056.root
    6871 6872 6873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum054 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum054 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum055 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum055 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum056 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum056 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134783) =
      [(6871, 2), (6872, 2), (6873, 2)])

/-- Fully split scalar CSR row 134784, above 69661. -/
theorem row_134784 : ordinaryPi (FullData.A.row (134784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69661) := ⟨Elkies28.K28R034.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134784 : Fin 149155) 69661
    Elkies28.K28R034.datum059.translatedRoot Elkies28.K28R034.datum060.translatedRoot Elkies28.K28R034.datum061.translatedRoot
    Elkies28.K28R034.datum059.exponent Elkies28.K28R034.datum060.exponent Elkies28.K28R034.datum061.exponent
    Elkies28.K28R034.datum059.root Elkies28.K28R034.datum060.root Elkies28.K28R034.datum061.root
    6876 6877 6878
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum059 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum059 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum060 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum060 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum061 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum061 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6878, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134784) =
      [(6876, 2), (6877, 2), (6878, 2)])

/-- Fully split scalar CSR row 134785, above 69829. -/
theorem row_134785 : ordinaryPi (FullData.A.row (134785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69829) := ⟨Elkies28.K28R034.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134785 : Fin 149155) 69829
    Elkies28.K28R034.datum070.translatedRoot Elkies28.K28R034.datum071.translatedRoot Elkies28.K28R034.datum072.translatedRoot
    Elkies28.K28R034.datum070.exponent Elkies28.K28R034.datum071.exponent Elkies28.K28R034.datum072.exponent
    Elkies28.K28R034.datum070.root Elkies28.K28R034.datum071.root Elkies28.K28R034.datum072.root
    6887 6888 6889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum070 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum070 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum071 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum071 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum072 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum072 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134785) =
      [(6887, 2), (6888, 2), (6889, 2)])

/-- Fully split scalar CSR row 134786, above 69899. -/
theorem row_134786 : ordinaryPi (FullData.A.row (134786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69899) := ⟨Elkies28.K28R034.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134786 : Fin 149155) 69899
    Elkies28.K28R034.datum076.translatedRoot Elkies28.K28R034.datum077.translatedRoot Elkies28.K28R034.datum078.translatedRoot
    Elkies28.K28R034.datum076.exponent Elkies28.K28R034.datum077.exponent Elkies28.K28R034.datum078.exponent
    Elkies28.K28R034.datum076.root Elkies28.K28R034.datum077.root Elkies28.K28R034.datum078.root
    6893 6894 6895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum076 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum076 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum077 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum077 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum078 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum078 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum078 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134786) =
      [(6893, 2), (6894, 2), (6895, 2)])

/-- Fully split scalar CSR row 134787, above 69991. -/
theorem row_134787 : ordinaryPi (FullData.A.row (134787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 69991) := ⟨Elkies28.K28R034.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134787 : Fin 149155) 69991
    Elkies28.K28R034.datum082.translatedRoot Elkies28.K28R034.datum083.translatedRoot Elkies28.K28R034.datum084.translatedRoot
    Elkies28.K28R034.datum082.exponent Elkies28.K28R034.datum083.exponent Elkies28.K28R034.datum084.exponent
    Elkies28.K28R034.datum082.root Elkies28.K28R034.datum083.root Elkies28.K28R034.datum084.root
    6899 6900 6901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum082 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum082 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum083 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum083 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum084 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum084 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134787) =
      [(6899, 2), (6900, 2), (6901, 2)])

/-- Fully split scalar CSR row 134788, above 70003. -/
theorem row_134788 : ordinaryPi (FullData.A.row (134788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70003) := ⟨Elkies28.K28R034.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134788 : Fin 149155) 70003
    Elkies28.K28R034.datum087.translatedRoot Elkies28.K28R034.datum088.translatedRoot Elkies28.K28R034.datum089.translatedRoot
    Elkies28.K28R034.datum087.exponent Elkies28.K28R034.datum088.exponent Elkies28.K28R034.datum089.exponent
    Elkies28.K28R034.datum087.root Elkies28.K28R034.datum088.root Elkies28.K28R034.datum089.root
    6904 6905 6906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum087 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum087 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum088 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum088 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum089 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum089 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134788) =
      [(6904, 2), (6905, 2), (6906, 2)])

/-- Fully split scalar CSR row 134789, above 70039. -/
theorem row_134789 : ordinaryPi (FullData.A.row (134789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70039) := ⟨Elkies28.K28R034.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134789 : Fin 149155) 70039
    Elkies28.K28R034.datum092.translatedRoot Elkies28.K28R034.datum093.translatedRoot Elkies28.K28R034.datum094.translatedRoot
    Elkies28.K28R034.datum092.exponent Elkies28.K28R034.datum093.exponent Elkies28.K28R034.datum094.exponent
    Elkies28.K28R034.datum092.root Elkies28.K28R034.datum093.root Elkies28.K28R034.datum094.root
    6909 6910 6911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum092 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum092 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum093 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum093 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum094 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum094 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134789) =
      [(6909, 2), (6910, 2), (6911, 2)])

/-- Fully split scalar CSR row 134790, above 70079. -/
theorem row_134790 : ordinaryPi (FullData.A.row (134790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70079) := ⟨Elkies28.K28R034.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134790 : Fin 149155) 70079
    Elkies28.K28R034.datum096.translatedRoot Elkies28.K28R034.datum097.translatedRoot Elkies28.K28R034.datum098.translatedRoot
    Elkies28.K28R034.datum096.exponent Elkies28.K28R034.datum097.exponent Elkies28.K28R034.datum098.exponent
    Elkies28.K28R034.datum096.root Elkies28.K28R034.datum097.root Elkies28.K28R034.datum098.root
    6913 6914 6915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum096 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum096 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum097 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum097 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum098 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum098 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134790) =
      [(6913, 2), (6914, 2), (6915, 2)])

/-- Fully split scalar CSR row 134791, above 70123. -/
theorem row_134791 : ordinaryPi (FullData.A.row (134791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70123) := ⟨Elkies28.K28R034.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134791 : Fin 149155) 70123
    Elkies28.K28R034.datum101.translatedRoot Elkies28.K28R034.datum102.translatedRoot Elkies28.K28R034.datum103.translatedRoot
    Elkies28.K28R034.datum101.exponent Elkies28.K28R034.datum102.exponent Elkies28.K28R034.datum103.exponent
    Elkies28.K28R034.datum101.root Elkies28.K28R034.datum102.root Elkies28.K28R034.datum103.root
    6918 6919 6920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum101 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum101 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum102 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum102 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum103 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum103 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134791) =
      [(6918, 2), (6919, 2), (6920, 2)])

/-- Fully split scalar CSR row 134792, above 70141. -/
theorem row_134792 : ordinaryPi (FullData.A.row (134792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70141) := ⟨Elkies28.K28R034.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134792 : Fin 149155) 70141
    Elkies28.K28R034.datum105.translatedRoot Elkies28.K28R034.datum106.translatedRoot Elkies28.K28R034.datum107.translatedRoot
    Elkies28.K28R034.datum105.exponent Elkies28.K28R034.datum106.exponent Elkies28.K28R034.datum107.exponent
    Elkies28.K28R034.datum105.root Elkies28.K28R034.datum106.root Elkies28.K28R034.datum107.root
    6922 6923 6924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum105 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum105 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum106 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum106 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum107 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum107 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134792) =
      [(6922, 2), (6923, 2), (6924, 2)])

/-- Fully split scalar CSR row 134793, above 70181. -/
theorem row_134793 : ordinaryPi (FullData.A.row (134793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70181) := ⟨Elkies28.K28R034.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134793 : Fin 149155) 70181
    Elkies28.K28R034.datum111.translatedRoot Elkies28.K28R034.datum112.translatedRoot Elkies28.K28R034.datum113.translatedRoot
    Elkies28.K28R034.datum111.exponent Elkies28.K28R034.datum112.exponent Elkies28.K28R034.datum113.exponent
    Elkies28.K28R034.datum111.root Elkies28.K28R034.datum112.root Elkies28.K28R034.datum113.root
    6928 6929 6930
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum111 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum111 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum112 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum112 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum113 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum113 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6930, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134793) =
      [(6928, 2), (6929, 2), (6930, 2)])

/-- Fully split scalar CSR row 134794, above 70223. -/
theorem row_134794 : ordinaryPi (FullData.A.row (134794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70223) := ⟨Elkies28.K28R034.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134794 : Fin 149155) 70223
    Elkies28.K28R034.datum117.translatedRoot Elkies28.K28R034.datum118.translatedRoot Elkies28.K28R034.datum119.translatedRoot
    Elkies28.K28R034.datum117.exponent Elkies28.K28R034.datum118.exponent Elkies28.K28R034.datum119.exponent
    Elkies28.K28R034.datum117.root Elkies28.K28R034.datum118.root Elkies28.K28R034.datum119.root
    6934 6935 6936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum117 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum117 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum118 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum118 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum119 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum119 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134794) =
      [(6934, 2), (6935, 2), (6936, 2)])

/-- Fully split scalar CSR row 134795, above 70439. -/
theorem row_134795 : ordinaryPi (FullData.A.row (134795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70439) := ⟨Elkies28.K28R034.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134795 : Fin 149155) 70439
    Elkies28.K28R034.datum128.translatedRoot Elkies28.K28R034.datum129.translatedRoot Elkies28.K28R034.datum130.translatedRoot
    Elkies28.K28R034.datum128.exponent Elkies28.K28R034.datum129.exponent Elkies28.K28R034.datum130.exponent
    Elkies28.K28R034.datum128.root Elkies28.K28R034.datum129.root Elkies28.K28R034.datum130.root
    6945 6946 6947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum128 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum128 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum129 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum129 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum130 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum130 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134795) =
      [(6945, 2), (6946, 2), (6947, 2)])

/-- Fully split scalar CSR row 134796, above 70451. -/
theorem row_134796 : ordinaryPi (FullData.A.row (134796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70451) := ⟨Elkies28.K28R034.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134796 : Fin 149155) 70451
    Elkies28.K28R034.datum131.translatedRoot Elkies28.K28R034.datum132.translatedRoot Elkies28.K28R034.datum133.translatedRoot
    Elkies28.K28R034.datum131.exponent Elkies28.K28R034.datum132.exponent Elkies28.K28R034.datum133.exponent
    Elkies28.K28R034.datum131.root Elkies28.K28R034.datum132.root Elkies28.K28R034.datum133.root
    6948 6949 6950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum131 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum131 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum132 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum132 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum133 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum133 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134796) =
      [(6948, 2), (6949, 2), (6950, 2)])

/-- Fully split scalar CSR row 134797, above 70457. -/
theorem row_134797 : ordinaryPi (FullData.A.row (134797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70457) := ⟨Elkies28.K28R034.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134797 : Fin 149155) 70457
    Elkies28.K28R034.datum134.translatedRoot Elkies28.K28R034.datum135.translatedRoot Elkies28.K28R034.datum136.translatedRoot
    Elkies28.K28R034.datum134.exponent Elkies28.K28R034.datum135.exponent Elkies28.K28R034.datum136.exponent
    Elkies28.K28R034.datum134.root Elkies28.K28R034.datum135.root Elkies28.K28R034.datum136.root
    6951 6952 6953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum134 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum134 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum135 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum135 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum136 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum136 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134797) =
      [(6951, 2), (6952, 2), (6953, 2)])

/-- Fully split scalar CSR row 134798, above 70487. -/
theorem row_134798 : ordinaryPi (FullData.A.row (134798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70487) := ⟨Elkies28.K28R034.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134798 : Fin 149155) 70487
    Elkies28.K28R034.datum139.translatedRoot Elkies28.K28R034.datum140.translatedRoot Elkies28.K28R034.datum141.translatedRoot
    Elkies28.K28R034.datum139.exponent Elkies28.K28R034.datum140.exponent Elkies28.K28R034.datum141.exponent
    Elkies28.K28R034.datum139.root Elkies28.K28R034.datum140.root Elkies28.K28R034.datum141.root
    6956 6957 6958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum139 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum139 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum140 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum140 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum141 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum141 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134798) =
      [(6956, 2), (6957, 2), (6958, 2)])

/-- Fully split scalar CSR row 134799, above 70627. -/
theorem row_134799 : ordinaryPi (FullData.A.row (134799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70627) := ⟨Elkies28.K28R034.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134799 : Fin 149155) 70627
    Elkies28.K28R034.datum149.translatedRoot Elkies28.K28R034.datum150.translatedRoot Elkies28.K28R034.datum151.translatedRoot
    Elkies28.K28R034.datum149.exponent Elkies28.K28R034.datum150.exponent Elkies28.K28R034.datum151.exponent
    Elkies28.K28R034.datum149.root Elkies28.K28R034.datum150.root Elkies28.K28R034.datum151.root
    6966 6967 6968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum149 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum149 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum150 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum150 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum151 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum151 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134799) =
      [(6966, 2), (6967, 2), (6968, 2)])

/-- Fully split scalar CSR row 134800, above 70639. -/
theorem row_134800 : ordinaryPi (FullData.A.row (134800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70639) := ⟨Elkies28.K28R034.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134800 : Fin 149155) 70639
    Elkies28.K28R034.datum152.translatedRoot Elkies28.K28R034.datum153.translatedRoot Elkies28.K28R034.datum154.translatedRoot
    Elkies28.K28R034.datum152.exponent Elkies28.K28R034.datum153.exponent Elkies28.K28R034.datum154.exponent
    Elkies28.K28R034.datum152.root Elkies28.K28R034.datum153.root Elkies28.K28R034.datum154.root
    6969 6970 6971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum152 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum152 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum153 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum153 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum154 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum154 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134800) =
      [(6969, 2), (6970, 2), (6971, 2)])

/-- Fully split scalar CSR row 134801, above 70843. -/
theorem row_134801 : ordinaryPi (FullData.A.row (134801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70843) := ⟨Elkies28.K28R034.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134801 : Fin 149155) 70843
    Elkies28.K28R034.datum159.translatedRoot Elkies28.K28R034.datum160.translatedRoot Elkies28.K28R034.datum161.translatedRoot
    Elkies28.K28R034.datum159.exponent Elkies28.K28R034.datum160.exponent Elkies28.K28R034.datum161.exponent
    Elkies28.K28R034.datum159.root Elkies28.K28R034.datum160.root Elkies28.K28R034.datum161.root
    6976 6977 6978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum159 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum159 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum160 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum160 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum161 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum161 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134801) =
      [(6976, 2), (6977, 2), (6978, 2)])

/-- Fully split scalar CSR row 134802, above 70867. -/
theorem row_134802 : ordinaryPi (FullData.A.row (134802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70867) := ⟨Elkies28.K28R034.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134802 : Fin 149155) 70867
    Elkies28.K28R034.datum164.translatedRoot Elkies28.K28R034.datum165.translatedRoot Elkies28.K28R034.datum166.translatedRoot
    Elkies28.K28R034.datum164.exponent Elkies28.K28R034.datum165.exponent Elkies28.K28R034.datum166.exponent
    Elkies28.K28R034.datum164.root Elkies28.K28R034.datum165.root Elkies28.K28R034.datum166.root
    6981 6982 6983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum164 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum164 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum165 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum165 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum166 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum166 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134802) =
      [(6981, 2), (6982, 2), (6983, 2)])

/-- Fully split scalar CSR row 134803, above 70879. -/
theorem row_134803 : ordinaryPi (FullData.A.row (134803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70879) := ⟨Elkies28.K28R034.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134803 : Fin 149155) 70879
    Elkies28.K28R034.datum168.translatedRoot Elkies28.K28R034.datum169.translatedRoot Elkies28.K28R034.datum170.translatedRoot
    Elkies28.K28R034.datum168.exponent Elkies28.K28R034.datum169.exponent Elkies28.K28R034.datum170.exponent
    Elkies28.K28R034.datum168.root Elkies28.K28R034.datum169.root Elkies28.K28R034.datum170.root
    6985 6986 6987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum168 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum168 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum169 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum169 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum170 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum170 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134803) =
      [(6985, 2), (6986, 2), (6987, 2)])

/-- Fully split scalar CSR row 134804, above 70891. -/
theorem row_134804 : ordinaryPi (FullData.A.row (134804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 70891) := ⟨Elkies28.K28R034.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134804 : Fin 149155) 70891
    Elkies28.K28R034.datum171.translatedRoot Elkies28.K28R034.datum172.translatedRoot Elkies28.K28R034.datum173.translatedRoot
    Elkies28.K28R034.datum171.exponent Elkies28.K28R034.datum172.exponent Elkies28.K28R034.datum173.exponent
    Elkies28.K28R034.datum171.root Elkies28.K28R034.datum172.root Elkies28.K28R034.datum173.root
    6988 6989 6990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum171 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum171 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum172 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum172 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum173 ∈ Elkies28.K28C034.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum173 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨6990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134804) =
      [(6988, 2), (6989, 2), (6990, 2)])

/-- Fully split scalar CSR row 134805, above 71023. -/
theorem row_134805 : ordinaryPi (FullData.A.row (134805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71023) := ⟨Elkies28.K28R034.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134805 : Fin 149155) 71023
    Elkies28.K28R034.datum183.translatedRoot Elkies28.K28R034.datum184.translatedRoot Elkies28.K28R034.datum185.translatedRoot
    Elkies28.K28R034.datum183.exponent Elkies28.K28R034.datum184.exponent Elkies28.K28R034.datum185.exponent
    Elkies28.K28R034.datum183.root Elkies28.K28R034.datum184.root Elkies28.K28R034.datum185.root
    7000 7001 7002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum183 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum183 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum184 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum184 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum185 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum185 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134805) =
      [(7000, 2), (7001, 2), (7002, 2)])

/-- Fully split scalar CSR row 134806, above 71039. -/
theorem row_134806 : ordinaryPi (FullData.A.row (134806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71039) := ⟨Elkies28.K28R034.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134806 : Fin 149155) 71039
    Elkies28.K28R034.datum186.translatedRoot Elkies28.K28R034.datum187.translatedRoot Elkies28.K28R034.datum188.translatedRoot
    Elkies28.K28R034.datum186.exponent Elkies28.K28R034.datum187.exponent Elkies28.K28R034.datum188.exponent
    Elkies28.K28R034.datum186.root Elkies28.K28R034.datum187.root Elkies28.K28R034.datum188.root
    7003 7004 7005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum186 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum186 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum187 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum187 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum188 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum188 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134806) =
      [(7003, 2), (7004, 2), (7005, 2)])

/-- Fully split scalar CSR row 134807, above 71059. -/
theorem row_134807 : ordinaryPi (FullData.A.row (134807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71059) := ⟨Elkies28.K28R034.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134807 : Fin 149155) 71059
    Elkies28.K28R034.datum189.translatedRoot Elkies28.K28R034.datum190.translatedRoot Elkies28.K28R034.datum191.translatedRoot
    Elkies28.K28R034.datum189.exponent Elkies28.K28R034.datum190.exponent Elkies28.K28R034.datum191.exponent
    Elkies28.K28R034.datum189.root Elkies28.K28R034.datum190.root Elkies28.K28R034.datum191.root
    7006 7007 7008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum189 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum189 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum190 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum190 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum191 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum191 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134807) =
      [(7006, 2), (7007, 2), (7008, 2)])

/-- Fully split scalar CSR row 134808, above 71129. -/
theorem row_134808 : ordinaryPi (FullData.A.row (134808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71129) := ⟨Elkies28.K28R034.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134808 : Fin 149155) 71129
    Elkies28.K28R034.datum195.translatedRoot Elkies28.K28R034.datum196.translatedRoot Elkies28.K28R034.datum197.translatedRoot
    Elkies28.K28R034.datum195.exponent Elkies28.K28R034.datum196.exponent Elkies28.K28R034.datum197.exponent
    Elkies28.K28R034.datum195.root Elkies28.K28R034.datum196.root Elkies28.K28R034.datum197.root
    7012 7013 7014
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum195 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum195 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum196 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum196 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum197 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum197 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7014, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134808) =
      [(7012, 2), (7013, 2), (7014, 2)])

/-- Fully split scalar CSR row 134809, above 71237. -/
theorem row_134809 : ordinaryPi (FullData.A.row (134809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71237) := ⟨Elkies28.K28R035.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134809 : Fin 149155) 71237
    Elkies28.K28R035.datum005.translatedRoot Elkies28.K28R035.datum006.translatedRoot Elkies28.K28R035.datum007.translatedRoot
    Elkies28.K28R035.datum005.exponent Elkies28.K28R035.datum006.exponent Elkies28.K28R035.datum007.exponent
    Elkies28.K28R035.datum005.root Elkies28.K28R035.datum006.root Elkies28.K28R035.datum007.root
    7022 7023 7024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum005 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum005 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum006 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum006 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum007 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum007 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134809) =
      [(7022, 2), (7023, 2), (7024, 2)])

/-- Fully split scalar CSR row 134810, above 71333. -/
theorem row_134810 : ordinaryPi (FullData.A.row (134810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71333) := ⟨Elkies28.K28R035.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134810 : Fin 149155) 71333
    Elkies28.K28R035.datum015.translatedRoot Elkies28.K28R035.datum016.translatedRoot Elkies28.K28R035.datum017.translatedRoot
    Elkies28.K28R035.datum015.exponent Elkies28.K28R035.datum016.exponent Elkies28.K28R035.datum017.exponent
    Elkies28.K28R035.datum015.root Elkies28.K28R035.datum016.root Elkies28.K28R035.datum017.root
    7032 7033 7034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum015 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum015 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum016 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum016 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum017 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum017 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134810) =
      [(7032, 2), (7033, 2), (7034, 2)])

/-- Fully split scalar CSR row 134811, above 71359. -/
theorem row_134811 : ordinaryPi (FullData.A.row (134811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71359) := ⟨Elkies28.K28R035.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134811 : Fin 149155) 71359
    Elkies28.K28R035.datum022.translatedRoot Elkies28.K28R035.datum023.translatedRoot Elkies28.K28R035.datum024.translatedRoot
    Elkies28.K28R035.datum022.exponent Elkies28.K28R035.datum023.exponent Elkies28.K28R035.datum024.exponent
    Elkies28.K28R035.datum022.root Elkies28.K28R035.datum023.root Elkies28.K28R035.datum024.root
    7039 7040 7041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum022 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum022 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum023 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum023 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum024 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum024 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134811) =
      [(7039, 2), (7040, 2), (7041, 2)])

/-- Fully split scalar CSR row 134812, above 71399. -/
theorem row_134812 : ordinaryPi (FullData.A.row (134812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71399) := ⟨Elkies28.K28R035.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134812 : Fin 149155) 71399
    Elkies28.K28R035.datum026.translatedRoot Elkies28.K28R035.datum027.translatedRoot Elkies28.K28R035.datum028.translatedRoot
    Elkies28.K28R035.datum026.exponent Elkies28.K28R035.datum027.exponent Elkies28.K28R035.datum028.exponent
    Elkies28.K28R035.datum026.root Elkies28.K28R035.datum027.root Elkies28.K28R035.datum028.root
    7043 7044 7045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum026 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum026 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum027 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum027 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum028 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum028 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134812) =
      [(7043, 2), (7044, 2), (7045, 2)])

/-- Fully split scalar CSR row 134813, above 71411. -/
theorem row_134813 : ordinaryPi (FullData.A.row (134813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71411) := ⟨Elkies28.K28R035.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134813 : Fin 149155) 71411
    Elkies28.K28R035.datum029.translatedRoot Elkies28.K28R035.datum030.translatedRoot Elkies28.K28R035.datum031.translatedRoot
    Elkies28.K28R035.datum029.exponent Elkies28.K28R035.datum030.exponent Elkies28.K28R035.datum031.exponent
    Elkies28.K28R035.datum029.root Elkies28.K28R035.datum030.root Elkies28.K28R035.datum031.root
    7046 7047 7048
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum029 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum029 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum030 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum030 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum031 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum031 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7048, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134813) =
      [(7046, 2), (7047, 2), (7048, 2)])

/-- Fully split scalar CSR row 134814, above 71537. -/
theorem row_134814 : ordinaryPi (FullData.A.row (134814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71537) := ⟨Elkies28.K28R035.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134814 : Fin 149155) 71537
    Elkies28.K28R035.datum037.translatedRoot Elkies28.K28R035.datum038.translatedRoot Elkies28.K28R035.datum039.translatedRoot
    Elkies28.K28R035.datum037.exponent Elkies28.K28R035.datum038.exponent Elkies28.K28R035.datum039.exponent
    Elkies28.K28R035.datum037.root Elkies28.K28R035.datum038.root Elkies28.K28R035.datum039.root
    7054 7055 7056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum037 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum037 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum038 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum038 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum039 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum039 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134814) =
      [(7054, 2), (7055, 2), (7056, 2)])

/-- Fully split scalar CSR row 134815, above 71593. -/
theorem row_134815 : ordinaryPi (FullData.A.row (134815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71593) := ⟨Elkies28.K28R035.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134815 : Fin 149155) 71593
    Elkies28.K28R035.datum043.translatedRoot Elkies28.K28R035.datum044.translatedRoot Elkies28.K28R035.datum045.translatedRoot
    Elkies28.K28R035.datum043.exponent Elkies28.K28R035.datum044.exponent Elkies28.K28R035.datum045.exponent
    Elkies28.K28R035.datum043.root Elkies28.K28R035.datum044.root Elkies28.K28R035.datum045.root
    7060 7061 7062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum043 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum043 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum044 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum044 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum045 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum045 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134815) =
      [(7060, 2), (7061, 2), (7062, 2)])

/-- Fully split scalar CSR row 134816, above 71647. -/
theorem row_134816 : ordinaryPi (FullData.A.row (134816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71647) := ⟨Elkies28.K28R035.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134816 : Fin 149155) 71647
    Elkies28.K28R035.datum047.translatedRoot Elkies28.K28R035.datum048.translatedRoot Elkies28.K28R035.datum049.translatedRoot
    Elkies28.K28R035.datum047.exponent Elkies28.K28R035.datum048.exponent Elkies28.K28R035.datum049.exponent
    Elkies28.K28R035.datum047.root Elkies28.K28R035.datum048.root Elkies28.K28R035.datum049.root
    7064 7065 7066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum047 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum047 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum048 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum048 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum049 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum049 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134816) =
      [(7064, 2), (7065, 2), (7066, 2)])

/-- Fully split scalar CSR row 134817, above 71671. -/
theorem row_134817 : ordinaryPi (FullData.A.row (134817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71671) := ⟨Elkies28.K28R035.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134817 : Fin 149155) 71671
    Elkies28.K28R035.datum051.translatedRoot Elkies28.K28R035.datum052.translatedRoot Elkies28.K28R035.datum053.translatedRoot
    Elkies28.K28R035.datum051.exponent Elkies28.K28R035.datum052.exponent Elkies28.K28R035.datum053.exponent
    Elkies28.K28R035.datum051.root Elkies28.K28R035.datum052.root Elkies28.K28R035.datum053.root
    7068 7069 7070
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum051 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum051 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum052 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum052 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum053 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum053 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7070, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134817) =
      [(7068, 2), (7069, 2), (7070, 2)])

/-- Fully split scalar CSR row 134818, above 71741. -/
theorem row_134818 : ordinaryPi (FullData.A.row (134818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71741) := ⟨Elkies28.K28R035.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134818 : Fin 149155) 71741
    Elkies28.K28R035.datum057.translatedRoot Elkies28.K28R035.datum058.translatedRoot Elkies28.K28R035.datum059.translatedRoot
    Elkies28.K28R035.datum057.exponent Elkies28.K28R035.datum058.exponent Elkies28.K28R035.datum059.exponent
    Elkies28.K28R035.datum057.root Elkies28.K28R035.datum058.root Elkies28.K28R035.datum059.root
    7074 7075 7076
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum057 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum057 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum058 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum058 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum059 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum059 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7076, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134818) =
      [(7074, 2), (7075, 2), (7076, 2)])

/-- Fully split scalar CSR row 134819, above 71821. -/
theorem row_134819 : ordinaryPi (FullData.A.row (134819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71821) := ⟨Elkies28.K28R035.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134819 : Fin 149155) 71821
    Elkies28.K28R035.datum065.translatedRoot Elkies28.K28R035.datum066.translatedRoot Elkies28.K28R035.datum067.translatedRoot
    Elkies28.K28R035.datum065.exponent Elkies28.K28R035.datum066.exponent Elkies28.K28R035.datum067.exponent
    Elkies28.K28R035.datum065.root Elkies28.K28R035.datum066.root Elkies28.K28R035.datum067.root
    7082 7083 7084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum065 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum065 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum066 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum066 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum067 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum067 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134819) =
      [(7082, 2), (7083, 2), (7084, 2)])

/-- Fully split scalar CSR row 134820, above 71849. -/
theorem row_134820 : ordinaryPi (FullData.A.row (134820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71849) := ⟨Elkies28.K28R035.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134820 : Fin 149155) 71849
    Elkies28.K28R035.datum069.translatedRoot Elkies28.K28R035.datum070.translatedRoot Elkies28.K28R035.datum071.translatedRoot
    Elkies28.K28R035.datum069.exponent Elkies28.K28R035.datum070.exponent Elkies28.K28R035.datum071.exponent
    Elkies28.K28R035.datum069.root Elkies28.K28R035.datum070.root Elkies28.K28R035.datum071.root
    7086 7087 7088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum069 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum069 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum070 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum070 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum071 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum071 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134820) =
      [(7086, 2), (7087, 2), (7088, 2)])

/-- Fully split scalar CSR row 134821, above 71861. -/
theorem row_134821 : ordinaryPi (FullData.A.row (134821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71861) := ⟨Elkies28.K28R035.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134821 : Fin 149155) 71861
    Elkies28.K28R035.datum072.translatedRoot Elkies28.K28R035.datum073.translatedRoot Elkies28.K28R035.datum074.translatedRoot
    Elkies28.K28R035.datum072.exponent Elkies28.K28R035.datum073.exponent Elkies28.K28R035.datum074.exponent
    Elkies28.K28R035.datum072.root Elkies28.K28R035.datum073.root Elkies28.K28R035.datum074.root
    7089 7090 7091
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum072 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum072 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum073 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum073 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum074 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum074 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7091, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134821) =
      [(7089, 2), (7090, 2), (7091, 2)])

/-- Fully split scalar CSR row 134822, above 71867. -/
theorem row_134822 : ordinaryPi (FullData.A.row (134822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71867) := ⟨Elkies28.K28R035.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134822 : Fin 149155) 71867
    Elkies28.K28R035.datum075.translatedRoot Elkies28.K28R035.datum076.translatedRoot Elkies28.K28R035.datum077.translatedRoot
    Elkies28.K28R035.datum075.exponent Elkies28.K28R035.datum076.exponent Elkies28.K28R035.datum077.exponent
    Elkies28.K28R035.datum075.root Elkies28.K28R035.datum076.root Elkies28.K28R035.datum077.root
    7092 7093 7094
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum075 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum075 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum076 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum076 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum077 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum077 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum077 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7094, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134822) =
      [(7092, 2), (7093, 2), (7094, 2)])

/-- Fully split scalar CSR row 134823, above 71933. -/
theorem row_134823 : ordinaryPi (FullData.A.row (134823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71933) := ⟨Elkies28.K28R035.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134823 : Fin 149155) 71933
    Elkies28.K28R035.datum084.translatedRoot Elkies28.K28R035.datum085.translatedRoot Elkies28.K28R035.datum086.translatedRoot
    Elkies28.K28R035.datum084.exponent Elkies28.K28R035.datum085.exponent Elkies28.K28R035.datum086.exponent
    Elkies28.K28R035.datum084.root Elkies28.K28R035.datum085.root Elkies28.K28R035.datum086.root
    7101 7102 7103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum084 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum084 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum085 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum085 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum086 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum086 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134823) =
      [(7101, 2), (7102, 2), (7103, 2)])

/-- Fully split scalar CSR row 134824, above 71947. -/
theorem row_134824 : ordinaryPi (FullData.A.row (134824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 71947) := ⟨Elkies28.K28R035.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134824 : Fin 149155) 71947
    Elkies28.K28R035.datum088.translatedRoot Elkies28.K28R035.datum089.translatedRoot Elkies28.K28R035.datum090.translatedRoot
    Elkies28.K28R035.datum088.exponent Elkies28.K28R035.datum089.exponent Elkies28.K28R035.datum090.exponent
    Elkies28.K28R035.datum088.root Elkies28.K28R035.datum089.root Elkies28.K28R035.datum090.root
    7105 7106 7107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum088 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum088 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum089 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum089 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum090 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum090 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134824) =
      [(7105, 2), (7106, 2), (7107, 2)])

/-- Fully split scalar CSR row 134825, above 72019. -/
theorem row_134825 : ordinaryPi (FullData.A.row (134825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72019) := ⟨Elkies28.K28R035.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134825 : Fin 149155) 72019
    Elkies28.K28R035.datum093.translatedRoot Elkies28.K28R035.datum094.translatedRoot Elkies28.K28R035.datum095.translatedRoot
    Elkies28.K28R035.datum093.exponent Elkies28.K28R035.datum094.exponent Elkies28.K28R035.datum095.exponent
    Elkies28.K28R035.datum093.root Elkies28.K28R035.datum094.root Elkies28.K28R035.datum095.root
    7110 7111 7112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum093 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum093 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum094 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum094 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum095 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum095 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134825) =
      [(7110, 2), (7111, 2), (7112, 2)])

/-- Fully split scalar CSR row 134826, above 72109. -/
theorem row_134826 : ordinaryPi (FullData.A.row (134826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72109) := ⟨Elkies28.K28R035.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134826 : Fin 149155) 72109
    Elkies28.K28R035.datum098.translatedRoot Elkies28.K28R035.datum099.translatedRoot Elkies28.K28R035.datum100.translatedRoot
    Elkies28.K28R035.datum098.exponent Elkies28.K28R035.datum099.exponent Elkies28.K28R035.datum100.exponent
    Elkies28.K28R035.datum098.root Elkies28.K28R035.datum099.root Elkies28.K28R035.datum100.root
    7115 7116 7117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum098 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum098 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum099 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum099 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum100 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum100 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134826) =
      [(7115, 2), (7116, 2), (7117, 2)])

/-- Fully split scalar CSR row 134827, above 72161. -/
theorem row_134827 : ordinaryPi (FullData.A.row (134827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72161) := ⟨Elkies28.K28R035.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134827 : Fin 149155) 72161
    Elkies28.K28R035.datum101.translatedRoot Elkies28.K28R035.datum102.translatedRoot Elkies28.K28R035.datum103.translatedRoot
    Elkies28.K28R035.datum101.exponent Elkies28.K28R035.datum102.exponent Elkies28.K28R035.datum103.exponent
    Elkies28.K28R035.datum101.root Elkies28.K28R035.datum102.root Elkies28.K28R035.datum103.root
    7118 7119 7120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum101 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum101 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum102 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum102 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum103 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum103 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134827) =
      [(7118, 2), (7119, 2), (7120, 2)])

/-- Fully split scalar CSR row 134828, above 72221. -/
theorem row_134828 : ordinaryPi (FullData.A.row (134828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72221) := ⟨Elkies28.K28R035.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134828 : Fin 149155) 72221
    Elkies28.K28R035.datum106.translatedRoot Elkies28.K28R035.datum107.translatedRoot Elkies28.K28R035.datum108.translatedRoot
    Elkies28.K28R035.datum106.exponent Elkies28.K28R035.datum107.exponent Elkies28.K28R035.datum108.exponent
    Elkies28.K28R035.datum106.root Elkies28.K28R035.datum107.root Elkies28.K28R035.datum108.root
    7123 7124 7125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum106 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum106 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum107 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum107 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum108 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum108 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134828) =
      [(7123, 2), (7124, 2), (7125, 2)])

/-- Fully split scalar CSR row 134829, above 72229. -/
theorem row_134829 : ordinaryPi (FullData.A.row (134829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72229) := ⟨Elkies28.K28R035.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134829 : Fin 149155) 72229
    Elkies28.K28R035.datum111.translatedRoot Elkies28.K28R035.datum112.translatedRoot Elkies28.K28R035.datum113.translatedRoot
    Elkies28.K28R035.datum111.exponent Elkies28.K28R035.datum112.exponent Elkies28.K28R035.datum113.exponent
    Elkies28.K28R035.datum111.root Elkies28.K28R035.datum112.root Elkies28.K28R035.datum113.root
    7128 7129 7130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum111 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum111 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum112 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum112 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum113 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum113 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134829) =
      [(7128, 2), (7129, 2), (7130, 2)])

/-- Fully split scalar CSR row 134830, above 72559. -/
theorem row_134830 : ordinaryPi (FullData.A.row (134830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72559) := ⟨Elkies28.K28R035.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134830 : Fin 149155) 72559
    Elkies28.K28R035.datum131.translatedRoot Elkies28.K28R035.datum132.translatedRoot Elkies28.K28R035.datum133.translatedRoot
    Elkies28.K28R035.datum131.exponent Elkies28.K28R035.datum132.exponent Elkies28.K28R035.datum133.exponent
    Elkies28.K28R035.datum131.root Elkies28.K28R035.datum132.root Elkies28.K28R035.datum133.root
    7148 7149 7150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum131 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum131 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum132 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum132 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum133 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum133 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134830) =
      [(7148, 2), (7149, 2), (7150, 2)])

/-- Fully split scalar CSR row 134831, above 72613. -/
theorem row_134831 : ordinaryPi (FullData.A.row (134831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72613) := ⟨Elkies28.K28R035.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134831 : Fin 149155) 72613
    Elkies28.K28R035.datum135.translatedRoot Elkies28.K28R035.datum136.translatedRoot Elkies28.K28R035.datum137.translatedRoot
    Elkies28.K28R035.datum135.exponent Elkies28.K28R035.datum136.exponent Elkies28.K28R035.datum137.exponent
    Elkies28.K28R035.datum135.root Elkies28.K28R035.datum136.root Elkies28.K28R035.datum137.root
    7152 7153 7154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum135 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum135 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum136 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum136 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum137 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum137 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134831) =
      [(7152, 2), (7153, 2), (7154, 2)])

/-- Fully split scalar CSR row 134832, above 72649. -/
theorem row_134832 : ordinaryPi (FullData.A.row (134832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72649) := ⟨Elkies28.K28R035.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134832 : Fin 149155) 72649
    Elkies28.K28R035.datum141.translatedRoot Elkies28.K28R035.datum142.translatedRoot Elkies28.K28R035.datum143.translatedRoot
    Elkies28.K28R035.datum141.exponent Elkies28.K28R035.datum142.exponent Elkies28.K28R035.datum143.exponent
    Elkies28.K28R035.datum141.root Elkies28.K28R035.datum142.root Elkies28.K28R035.datum143.root
    7158 7159 7160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum141 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum141 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum142 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum142 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum143 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum143 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134832) =
      [(7158, 2), (7159, 2), (7160, 2)])

/-- Fully split scalar CSR row 134833, above 72671. -/
theorem row_134833 : ordinaryPi (FullData.A.row (134833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72671) := ⟨Elkies28.K28R035.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134833 : Fin 149155) 72671
    Elkies28.K28R035.datum144.translatedRoot Elkies28.K28R035.datum145.translatedRoot Elkies28.K28R035.datum146.translatedRoot
    Elkies28.K28R035.datum144.exponent Elkies28.K28R035.datum145.exponent Elkies28.K28R035.datum146.exponent
    Elkies28.K28R035.datum144.root Elkies28.K28R035.datum145.root Elkies28.K28R035.datum146.root
    7161 7162 7163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum144 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum144 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum145 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum145 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum146 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum146 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134833) =
      [(7161, 2), (7162, 2), (7163, 2)])

/-- Fully split scalar CSR row 134834, above 72689. -/
theorem row_134834 : ordinaryPi (FullData.A.row (134834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72689) := ⟨Elkies28.K28R035.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134834 : Fin 149155) 72689
    Elkies28.K28R035.datum149.translatedRoot Elkies28.K28R035.datum150.translatedRoot Elkies28.K28R035.datum151.translatedRoot
    Elkies28.K28R035.datum149.exponent Elkies28.K28R035.datum150.exponent Elkies28.K28R035.datum151.exponent
    Elkies28.K28R035.datum149.root Elkies28.K28R035.datum150.root Elkies28.K28R035.datum151.root
    7166 7167 7168
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum149 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum149 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum150 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum150 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum151 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum151 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7168, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134834) =
      [(7166, 2), (7167, 2), (7168, 2)])

/-- Fully split scalar CSR row 134835, above 72763. -/
theorem row_134835 : ordinaryPi (FullData.A.row (134835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72763) := ⟨Elkies28.K28R035.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134835 : Fin 149155) 72763
    Elkies28.K28R035.datum156.translatedRoot Elkies28.K28R035.datum157.translatedRoot Elkies28.K28R035.datum158.translatedRoot
    Elkies28.K28R035.datum156.exponent Elkies28.K28R035.datum157.exponent Elkies28.K28R035.datum158.exponent
    Elkies28.K28R035.datum156.root Elkies28.K28R035.datum157.root Elkies28.K28R035.datum158.root
    7173 7174 7175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum156 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum156 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum157 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum157 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum158 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum158 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134835) =
      [(7173, 2), (7174, 2), (7175, 2)])

/-- Fully split scalar CSR row 134836, above 72767. -/
theorem row_134836 : ordinaryPi (FullData.A.row (134836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72767) := ⟨Elkies28.K28R035.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134836 : Fin 149155) 72767
    Elkies28.K28R035.datum159.translatedRoot Elkies28.K28R035.datum160.translatedRoot Elkies28.K28R035.datum161.translatedRoot
    Elkies28.K28R035.datum159.exponent Elkies28.K28R035.datum160.exponent Elkies28.K28R035.datum161.exponent
    Elkies28.K28R035.datum159.root Elkies28.K28R035.datum160.root Elkies28.K28R035.datum161.root
    7176 7177 7178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum159 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum159 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum160 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum160 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum161 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum161 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134836) =
      [(7176, 2), (7177, 2), (7178, 2)])

/-- Fully split scalar CSR row 134837, above 72797. -/
theorem row_134837 : ordinaryPi (FullData.A.row (134837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72797) := ⟨Elkies28.K28R035.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134837 : Fin 149155) 72797
    Elkies28.K28R035.datum162.translatedRoot Elkies28.K28R035.datum163.translatedRoot Elkies28.K28R035.datum164.translatedRoot
    Elkies28.K28R035.datum162.exponent Elkies28.K28R035.datum163.exponent Elkies28.K28R035.datum164.exponent
    Elkies28.K28R035.datum162.root Elkies28.K28R035.datum163.root Elkies28.K28R035.datum164.root
    7179 7180 7181
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum162 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum162 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum163 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum163 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum164 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum164 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7181, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134837) =
      [(7179, 2), (7180, 2), (7181, 2)])

/-- Fully split scalar CSR row 134838, above 72859. -/
theorem row_134838 : ordinaryPi (FullData.A.row (134838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72859) := ⟨Elkies28.K28R035.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134838 : Fin 149155) 72859
    Elkies28.K28R035.datum166.translatedRoot Elkies28.K28R035.datum167.translatedRoot Elkies28.K28R035.datum168.translatedRoot
    Elkies28.K28R035.datum166.exponent Elkies28.K28R035.datum167.exponent Elkies28.K28R035.datum168.exponent
    Elkies28.K28R035.datum166.root Elkies28.K28R035.datum167.root Elkies28.K28R035.datum168.root
    7183 7184 7185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum166 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum166 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum167 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum167 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum168 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum168 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134838) =
      [(7183, 2), (7184, 2), (7185, 2)])

/-- Fully split scalar CSR row 134839, above 72883. -/
theorem row_134839 : ordinaryPi (FullData.A.row (134839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72883) := ⟨Elkies28.K28R035.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134839 : Fin 149155) 72883
    Elkies28.K28R035.datum170.translatedRoot Elkies28.K28R035.datum171.translatedRoot Elkies28.K28R035.datum172.translatedRoot
    Elkies28.K28R035.datum170.exponent Elkies28.K28R035.datum171.exponent Elkies28.K28R035.datum172.exponent
    Elkies28.K28R035.datum170.root Elkies28.K28R035.datum171.root Elkies28.K28R035.datum172.root
    7187 7188 7189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum170 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum170 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum171 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum171 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum172 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum172 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134839) =
      [(7187, 2), (7188, 2), (7189, 2)])

/-- Fully split scalar CSR row 134840, above 72889. -/
theorem row_134840 : ordinaryPi (FullData.A.row (134840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72889) := ⟨Elkies28.K28R035.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134840 : Fin 149155) 72889
    Elkies28.K28R035.datum173.translatedRoot Elkies28.K28R035.datum174.translatedRoot Elkies28.K28R035.datum175.translatedRoot
    Elkies28.K28R035.datum173.exponent Elkies28.K28R035.datum174.exponent Elkies28.K28R035.datum175.exponent
    Elkies28.K28R035.datum173.root Elkies28.K28R035.datum174.root Elkies28.K28R035.datum175.root
    7190 7191 7192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum173 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum173 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum174 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum174 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum175 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum175 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134840) =
      [(7190, 2), (7191, 2), (7192, 2)])

/-- Fully split scalar CSR row 134841, above 72893. -/
theorem row_134841 : ordinaryPi (FullData.A.row (134841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72893) := ⟨Elkies28.K28R035.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134841 : Fin 149155) 72893
    Elkies28.K28R035.datum176.translatedRoot Elkies28.K28R035.datum177.translatedRoot Elkies28.K28R035.datum178.translatedRoot
    Elkies28.K28R035.datum176.exponent Elkies28.K28R035.datum177.exponent Elkies28.K28R035.datum178.exponent
    Elkies28.K28R035.datum176.root Elkies28.K28R035.datum177.root Elkies28.K28R035.datum178.root
    7193 7194 7195
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum176 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum176 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum177 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum177 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum178 ∈ Elkies28.K28C035.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum178 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7195, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134841) =
      [(7193, 2), (7194, 2), (7195, 2)])

/-- Fully split scalar CSR row 134842, above 72973. -/
theorem row_134842 : ordinaryPi (FullData.A.row (134842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 72973) := ⟨Elkies28.K28R035.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134842 : Fin 149155) 72973
    Elkies28.K28R035.datum185.translatedRoot Elkies28.K28R035.datum186.translatedRoot Elkies28.K28R035.datum187.translatedRoot
    Elkies28.K28R035.datum185.exponent Elkies28.K28R035.datum186.exponent Elkies28.K28R035.datum187.exponent
    Elkies28.K28R035.datum185.root Elkies28.K28R035.datum186.root Elkies28.K28R035.datum187.root
    7202 7203 7204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum185 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum185 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum186 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum186 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum187 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum187 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134842) =
      [(7202, 2), (7203, 2), (7204, 2)])

/-- Fully split scalar CSR row 134843, above 73013. -/
theorem row_134843 : ordinaryPi (FullData.A.row (134843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73013) := ⟨Elkies28.K28R035.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134843 : Fin 149155) 73013
    Elkies28.K28R035.datum188.translatedRoot Elkies28.K28R035.datum189.translatedRoot Elkies28.K28R035.datum190.translatedRoot
    Elkies28.K28R035.datum188.exponent Elkies28.K28R035.datum189.exponent Elkies28.K28R035.datum190.exponent
    Elkies28.K28R035.datum188.root Elkies28.K28R035.datum189.root Elkies28.K28R035.datum190.root
    7205 7206 7207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum188 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum188 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum189 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum189 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum190 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum190 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134843) =
      [(7205, 2), (7206, 2), (7207, 2)])

/-- Fully split scalar CSR row 134844, above 73039. -/
theorem row_134844 : ordinaryPi (FullData.A.row (134844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73039) := ⟨Elkies28.K28R035.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134844 : Fin 149155) 73039
    Elkies28.K28R035.datum192.translatedRoot Elkies28.K28R035.datum193.translatedRoot Elkies28.K28R035.datum194.translatedRoot
    Elkies28.K28R035.datum192.exponent Elkies28.K28R035.datum193.exponent Elkies28.K28R035.datum194.exponent
    Elkies28.K28R035.datum192.root Elkies28.K28R035.datum193.root Elkies28.K28R035.datum194.root
    7209 7210 7211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum192 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum192 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum193 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum193 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum194 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum194 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134844) =
      [(7209, 2), (7210, 2), (7211, 2)])

/-- Fully split scalar CSR row 134845, above 73061. -/
theorem row_134845 : ordinaryPi (FullData.A.row (134845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 73061) := ⟨Elkies28.K28R035.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134845 : Fin 149155) 73061
    Elkies28.K28R035.datum196.translatedRoot Elkies28.K28R035.datum197.translatedRoot Elkies28.K28R035.datum198.translatedRoot
    Elkies28.K28R035.datum196.exponent Elkies28.K28R035.datum197.exponent Elkies28.K28R035.datum198.exponent
    Elkies28.K28R035.datum196.root Elkies28.K28R035.datum197.root Elkies28.K28R035.datum198.root
    7213 7214 7215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum196 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum196 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum197 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum197 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum198 ∈ Elkies28.K28C036.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum198 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134845) =
      [(7213, 2), (7214, 2), (7215, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
