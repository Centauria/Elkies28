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
/-- Fully split scalar CSR row 137646, above 272539. -/
theorem row_137646 : ordinaryPi (FullData.A.row (137646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272539) := ⟨Elkies28.K28Q016.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137646 : Fin 149155) 272539
    Elkies28.K28Q016.datum050.translatedRoot Elkies28.K28Q016.datum051.translatedRoot Elkies28.K28Q016.datum052.translatedRoot
    Elkies28.K28Q016.datum050.exponent Elkies28.K28Q016.datum051.exponent Elkies28.K28Q016.datum052.exponent
    Elkies28.K28Q016.datum050.root Elkies28.K28Q016.datum051.root Elkies28.K28Q016.datum052.root
    23867 23868 23869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum050 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum050 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum051 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum051 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum051 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum052 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum052 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum052 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137646) =
      [(23867, 2), (23868, 2), (23869, 2)])

/-- Fully split scalar CSR row 137647, above 272549. -/
theorem row_137647 : ordinaryPi (FullData.A.row (137647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272549) := ⟨Elkies28.K28Q016.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137647 : Fin 149155) 272549
    Elkies28.K28Q016.datum053.translatedRoot Elkies28.K28Q016.datum054.translatedRoot Elkies28.K28Q016.datum055.translatedRoot
    Elkies28.K28Q016.datum053.exponent Elkies28.K28Q016.datum054.exponent Elkies28.K28Q016.datum055.exponent
    Elkies28.K28Q016.datum053.root Elkies28.K28Q016.datum054.root Elkies28.K28Q016.datum055.root
    23870 23871 23872
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum053 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum053 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum054 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum054 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum055 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum055 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23872, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137647) =
      [(23870, 2), (23871, 2), (23872, 2)])

/-- Fully split scalar CSR row 137648, above 272563. -/
theorem row_137648 : ordinaryPi (FullData.A.row (137648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272563) := ⟨Elkies28.K28Q016.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137648 : Fin 149155) 272563
    Elkies28.K28Q016.datum056.translatedRoot Elkies28.K28Q016.datum057.translatedRoot Elkies28.K28Q016.datum058.translatedRoot
    Elkies28.K28Q016.datum056.exponent Elkies28.K28Q016.datum057.exponent Elkies28.K28Q016.datum058.exponent
    Elkies28.K28Q016.datum056.root Elkies28.K28Q016.datum057.root Elkies28.K28Q016.datum058.root
    23873 23874 23875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum056 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum056 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum057 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum057 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum058 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum058 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137648) =
      [(23873, 2), (23874, 2), (23875, 2)])

/-- Fully split scalar CSR row 137649, above 272603. -/
theorem row_137649 : ordinaryPi (FullData.A.row (137649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272603) := ⟨Elkies28.K28Q016.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137649 : Fin 149155) 272603
    Elkies28.K28Q016.datum061.translatedRoot Elkies28.K28Q016.datum062.translatedRoot Elkies28.K28Q016.datum063.translatedRoot
    Elkies28.K28Q016.datum061.exponent Elkies28.K28Q016.datum062.exponent Elkies28.K28Q016.datum063.exponent
    Elkies28.K28Q016.datum061.root Elkies28.K28Q016.datum062.root Elkies28.K28Q016.datum063.root
    23878 23879 23880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum061 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum061 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum062 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum062 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum063 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum063 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137649) =
      [(23878, 2), (23879, 2), (23880, 2)])

/-- Fully split scalar CSR row 137650, above 272759. -/
theorem row_137650 : ordinaryPi (FullData.A.row (137650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272759) := ⟨Elkies28.K28Q016.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137650 : Fin 149155) 272759
    Elkies28.K28Q016.datum066.translatedRoot Elkies28.K28Q016.datum067.translatedRoot Elkies28.K28Q016.datum068.translatedRoot
    Elkies28.K28Q016.datum066.exponent Elkies28.K28Q016.datum067.exponent Elkies28.K28Q016.datum068.exponent
    Elkies28.K28Q016.datum066.root Elkies28.K28Q016.datum067.root Elkies28.K28Q016.datum068.root
    23883 23884 23885
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum066 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum066 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum067 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum067 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum068 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum068 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23885, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137650) =
      [(23883, 2), (23884, 2), (23885, 2)])

/-- Fully split scalar CSR row 137651, above 272771. -/
theorem row_137651 : ordinaryPi (FullData.A.row (137651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272771) := ⟨Elkies28.K28Q016.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137651 : Fin 149155) 272771
    Elkies28.K28Q016.datum070.translatedRoot Elkies28.K28Q016.datum071.translatedRoot Elkies28.K28Q016.datum072.translatedRoot
    Elkies28.K28Q016.datum070.exponent Elkies28.K28Q016.datum071.exponent Elkies28.K28Q016.datum072.exponent
    Elkies28.K28Q016.datum070.root Elkies28.K28Q016.datum071.root Elkies28.K28Q016.datum072.root
    23887 23888 23889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum070 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum070 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum071 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum071 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum072 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum072 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137651) =
      [(23887, 2), (23888, 2), (23889, 2)])

/-- Fully split scalar CSR row 137652, above 272863. -/
theorem row_137652 : ordinaryPi (FullData.A.row (137652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272863) := ⟨Elkies28.K28Q016.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137652 : Fin 149155) 272863
    Elkies28.K28Q016.datum074.translatedRoot Elkies28.K28Q016.datum075.translatedRoot Elkies28.K28Q016.datum076.translatedRoot
    Elkies28.K28Q016.datum074.exponent Elkies28.K28Q016.datum075.exponent Elkies28.K28Q016.datum076.exponent
    Elkies28.K28Q016.datum074.root Elkies28.K28Q016.datum075.root Elkies28.K28Q016.datum076.root
    23891 23892 23893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum074 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum074 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum075 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum075 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum076 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum076 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137652) =
      [(23891, 2), (23892, 2), (23893, 2)])

/-- Fully split scalar CSR row 137653, above 272917. -/
theorem row_137653 : ordinaryPi (FullData.A.row (137653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272917) := ⟨Elkies28.K28Q016.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137653 : Fin 149155) 272917
    Elkies28.K28Q016.datum080.translatedRoot Elkies28.K28Q016.datum081.translatedRoot Elkies28.K28Q016.datum082.translatedRoot
    Elkies28.K28Q016.datum080.exponent Elkies28.K28Q016.datum081.exponent Elkies28.K28Q016.datum082.exponent
    Elkies28.K28Q016.datum080.root Elkies28.K28Q016.datum081.root Elkies28.K28Q016.datum082.root
    23897 23898 23899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum080 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum080 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum081 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum081 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum081 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum082 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum082 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137653) =
      [(23897, 2), (23898, 2), (23899, 2)])

/-- Fully split scalar CSR row 137654, above 273059. -/
theorem row_137654 : ordinaryPi (FullData.A.row (137654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 273059) := ⟨Elkies28.K28Q016.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137654 : Fin 149155) 273059
    Elkies28.K28Q016.datum091.translatedRoot Elkies28.K28Q016.datum092.translatedRoot Elkies28.K28Q016.datum093.translatedRoot
    Elkies28.K28Q016.datum091.exponent Elkies28.K28Q016.datum092.exponent Elkies28.K28Q016.datum093.exponent
    Elkies28.K28Q016.datum091.root Elkies28.K28Q016.datum092.root Elkies28.K28Q016.datum093.root
    23908 23909 23910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum091 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum091 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum092 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum092 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum093 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum093 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137654) =
      [(23908, 2), (23909, 2), (23910, 2)])

/-- Fully split scalar CSR row 137655, above 273271. -/
theorem row_137655 : ordinaryPi (FullData.A.row (137655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 273271) := ⟨Elkies28.K28Q016.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137655 : Fin 149155) 273271
    Elkies28.K28Q016.datum102.translatedRoot Elkies28.K28Q016.datum103.translatedRoot Elkies28.K28Q016.datum104.translatedRoot
    Elkies28.K28Q016.datum102.exponent Elkies28.K28Q016.datum103.exponent Elkies28.K28Q016.datum104.exponent
    Elkies28.K28Q016.datum102.root Elkies28.K28Q016.datum103.root Elkies28.K28Q016.datum104.root
    23919 23920 23921
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum102 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum102 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum103 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum103 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum104 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum104 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23921, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137655) =
      [(23919, 2), (23920, 2), (23921, 2)])

/-- Fully split scalar CSR row 137656, above 273503. -/
theorem row_137656 : ordinaryPi (FullData.A.row (137656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 273503) := ⟨Elkies28.K28Q016.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137656 : Fin 149155) 273503
    Elkies28.K28Q016.datum115.translatedRoot Elkies28.K28Q016.datum116.translatedRoot Elkies28.K28Q016.datum117.translatedRoot
    Elkies28.K28Q016.datum115.exponent Elkies28.K28Q016.datum116.exponent Elkies28.K28Q016.datum117.exponent
    Elkies28.K28Q016.datum115.root Elkies28.K28Q016.datum116.root Elkies28.K28Q016.datum117.root
    23932 23933 23934
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum115 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum115 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum116 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum116 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum117 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum117 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23934, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137656) =
      [(23932, 2), (23933, 2), (23934, 2)])

/-- Fully split scalar CSR row 137657, above 273929. -/
theorem row_137657 : ordinaryPi (FullData.A.row (137657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 273929) := ⟨Elkies28.K28Q016.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137657 : Fin 149155) 273929
    Elkies28.K28Q016.datum134.translatedRoot Elkies28.K28Q016.datum135.translatedRoot Elkies28.K28Q016.datum136.translatedRoot
    Elkies28.K28Q016.datum134.exponent Elkies28.K28Q016.datum135.exponent Elkies28.K28Q016.datum136.exponent
    Elkies28.K28Q016.datum134.root Elkies28.K28Q016.datum135.root Elkies28.K28Q016.datum136.root
    23951 23952 23953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum134 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum134 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum135 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum135 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum136 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum136 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137657) =
      [(23951, 2), (23952, 2), (23953, 2)])

/-- Fully split scalar CSR row 137658, above 273943. -/
theorem row_137658 : ordinaryPi (FullData.A.row (137658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 273943) := ⟨Elkies28.K28Q016.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137658 : Fin 149155) 273943
    Elkies28.K28Q016.datum138.translatedRoot Elkies28.K28Q016.datum139.translatedRoot Elkies28.K28Q016.datum140.translatedRoot
    Elkies28.K28Q016.datum138.exponent Elkies28.K28Q016.datum139.exponent Elkies28.K28Q016.datum140.exponent
    Elkies28.K28Q016.datum138.root Elkies28.K28Q016.datum139.root Elkies28.K28Q016.datum140.root
    23955 23956 23957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum138 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum138 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum139 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum139 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum140 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum140 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137658) =
      [(23955, 2), (23956, 2), (23957, 2)])

/-- Fully split scalar CSR row 137659, above 273971. -/
theorem row_137659 : ordinaryPi (FullData.A.row (137659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 273971) := ⟨Elkies28.K28Q016.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137659 : Fin 149155) 273971
    Elkies28.K28Q016.datum142.translatedRoot Elkies28.K28Q016.datum143.translatedRoot Elkies28.K28Q016.datum144.translatedRoot
    Elkies28.K28Q016.datum142.exponent Elkies28.K28Q016.datum143.exponent Elkies28.K28Q016.datum144.exponent
    Elkies28.K28Q016.datum142.root Elkies28.K28Q016.datum143.root Elkies28.K28Q016.datum144.root
    23959 23960 23961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum142 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum142 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum143 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum143 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum144 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum144 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137659) =
      [(23959, 2), (23960, 2), (23961, 2)])

/-- Fully split scalar CSR row 137660, above 273997. -/
theorem row_137660 : ordinaryPi (FullData.A.row (137660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 273997) := ⟨Elkies28.K28Q016.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137660 : Fin 149155) 273997
    Elkies28.K28Q016.datum146.translatedRoot Elkies28.K28Q016.datum147.translatedRoot Elkies28.K28Q016.datum148.translatedRoot
    Elkies28.K28Q016.datum146.exponent Elkies28.K28Q016.datum147.exponent Elkies28.K28Q016.datum148.exponent
    Elkies28.K28Q016.datum146.root Elkies28.K28Q016.datum147.root Elkies28.K28Q016.datum148.root
    23963 23964 23965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum146 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum146 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum147 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum147 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum148 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum148 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137660) =
      [(23963, 2), (23964, 2), (23965, 2)])

/-- Fully split scalar CSR row 137661, above 274061. -/
theorem row_137661 : ordinaryPi (FullData.A.row (137661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 274061) := ⟨Elkies28.K28Q016.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137661 : Fin 149155) 274061
    Elkies28.K28Q016.datum149.translatedRoot Elkies28.K28Q016.datum150.translatedRoot Elkies28.K28Q016.datum151.translatedRoot
    Elkies28.K28Q016.datum149.exponent Elkies28.K28Q016.datum150.exponent Elkies28.K28Q016.datum151.exponent
    Elkies28.K28Q016.datum149.root Elkies28.K28Q016.datum150.root Elkies28.K28Q016.datum151.root
    23966 23967 23968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum149 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum149 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum150 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum150 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum151 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum151 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137661) =
      [(23966, 2), (23967, 2), (23968, 2)])

/-- Fully split scalar CSR row 137662, above 274081. -/
theorem row_137662 : ordinaryPi (FullData.A.row (137662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 274081) := ⟨Elkies28.K28Q016.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137662 : Fin 149155) 274081
    Elkies28.K28Q016.datum152.translatedRoot Elkies28.K28Q016.datum153.translatedRoot Elkies28.K28Q016.datum154.translatedRoot
    Elkies28.K28Q016.datum152.exponent Elkies28.K28Q016.datum153.exponent Elkies28.K28Q016.datum154.exponent
    Elkies28.K28Q016.datum152.root Elkies28.K28Q016.datum153.root Elkies28.K28Q016.datum154.root
    23969 23970 23971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum152 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum152 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum153 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum153 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum154 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum154 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137662) =
      [(23969, 2), (23970, 2), (23971, 2)])

/-- Fully split scalar CSR row 137663, above 274139. -/
theorem row_137663 : ordinaryPi (FullData.A.row (137663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 274139) := ⟨Elkies28.K28Q016.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137663 : Fin 149155) 274139
    Elkies28.K28Q016.datum158.translatedRoot Elkies28.K28Q016.datum159.translatedRoot Elkies28.K28Q016.datum160.translatedRoot
    Elkies28.K28Q016.datum158.exponent Elkies28.K28Q016.datum159.exponent Elkies28.K28Q016.datum160.exponent
    Elkies28.K28Q016.datum158.root Elkies28.K28Q016.datum159.root Elkies28.K28Q016.datum160.root
    23975 23976 23977
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum158 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum158 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum159 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum159 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum160 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum160 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23977, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137663) =
      [(23975, 2), (23976, 2), (23977, 2)])

/-- Fully split scalar CSR row 137664, above 274277. -/
theorem row_137664 : ordinaryPi (FullData.A.row (137664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 274277) := ⟨Elkies28.K28Q016.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137664 : Fin 149155) 274277
    Elkies28.K28Q016.datum167.translatedRoot Elkies28.K28Q016.datum168.translatedRoot Elkies28.K28Q016.datum169.translatedRoot
    Elkies28.K28Q016.datum167.exponent Elkies28.K28Q016.datum168.exponent Elkies28.K28Q016.datum169.exponent
    Elkies28.K28Q016.datum167.root Elkies28.K28Q016.datum168.root Elkies28.K28Q016.datum169.root
    23984 23985 23986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum167 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum167 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum168 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum168 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum169 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum169 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137664) =
      [(23984, 2), (23985, 2), (23986, 2)])

/-- Fully split scalar CSR row 137665, above 274451. -/
theorem row_137665 : ordinaryPi (FullData.A.row (137665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 274451) := ⟨Elkies28.K28Q016.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137665 : Fin 149155) 274451
    Elkies28.K28Q016.datum179.translatedRoot Elkies28.K28Q016.datum180.translatedRoot Elkies28.K28Q016.datum181.translatedRoot
    Elkies28.K28Q016.datum179.exponent Elkies28.K28Q016.datum180.exponent Elkies28.K28Q016.datum181.exponent
    Elkies28.K28Q016.datum179.root Elkies28.K28Q016.datum180.root Elkies28.K28Q016.datum181.root
    23996 23997 23998
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum179 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum179 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum180 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum180 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum181 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum181 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23998, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137665) =
      [(23996, 2), (23997, 2), (23998, 2)])

/-- Fully split scalar CSR row 137666, above 274529. -/
theorem row_137666 : ordinaryPi (FullData.A.row (137666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 274529) := ⟨Elkies28.K28Q016.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137666 : Fin 149155) 274529
    Elkies28.K28Q016.datum185.translatedRoot Elkies28.K28Q016.datum186.translatedRoot Elkies28.K28Q016.datum187.translatedRoot
    Elkies28.K28Q016.datum185.exponent Elkies28.K28Q016.datum186.exponent Elkies28.K28Q016.datum187.exponent
    Elkies28.K28Q016.datum185.root Elkies28.K28Q016.datum186.root Elkies28.K28Q016.datum187.root
    24002 24003 24004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum185 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum185 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum186 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum186 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum187 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum187 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137666) =
      [(24002, 2), (24003, 2), (24004, 2)])

/-- Fully split scalar CSR row 137667, above 274667. -/
theorem row_137667 : ordinaryPi (FullData.A.row (137667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 274667) := ⟨Elkies28.K28Q016.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137667 : Fin 149155) 274667
    Elkies28.K28Q016.datum193.translatedRoot Elkies28.K28Q016.datum194.translatedRoot Elkies28.K28Q016.datum195.translatedRoot
    Elkies28.K28Q016.datum193.exponent Elkies28.K28Q016.datum194.exponent Elkies28.K28Q016.datum195.exponent
    Elkies28.K28Q016.datum193.root Elkies28.K28Q016.datum194.root Elkies28.K28Q016.datum195.root
    24010 24011 24012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum193 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum193 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum194 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum194 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum195 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum195 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137667) =
      [(24010, 2), (24011, 2), (24012, 2)])

/-- Fully split scalar CSR row 137668, above 274739. -/
theorem row_137668 : ordinaryPi (FullData.A.row (137668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 274739) := ⟨Elkies28.K28Q016.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137668 : Fin 149155) 274739
    Elkies28.K28Q016.datum200.translatedRoot Elkies28.K28Q016.datum201.translatedRoot Elkies28.K28Q016.datum202.translatedRoot
    Elkies28.K28Q016.datum200.exponent Elkies28.K28Q016.datum201.exponent Elkies28.K28Q016.datum202.exponent
    Elkies28.K28Q016.datum200.root Elkies28.K28Q016.datum201.root Elkies28.K28Q016.datum202.root
    24017 24018 24019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum200 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum200 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum200 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum201 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum201 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum201 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum202 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum202 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137668) =
      [(24017, 2), (24018, 2), (24019, 2)])

/-- Fully split scalar CSR row 137669, above 274843. -/
theorem row_137669 : ordinaryPi (FullData.A.row (137669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 274843) := ⟨Elkies28.K28Q016.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137669 : Fin 149155) 274843
    Elkies28.K28Q016.datum206.translatedRoot Elkies28.K28Q016.datum207.translatedRoot Elkies28.K28Q016.datum208.translatedRoot
    Elkies28.K28Q016.datum206.exponent Elkies28.K28Q016.datum207.exponent Elkies28.K28Q016.datum208.exponent
    Elkies28.K28Q016.datum206.root Elkies28.K28Q016.datum207.root Elkies28.K28Q016.datum208.root
    24023 24024 24025
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum206 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum206 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum207 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum207 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum207 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum208 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum208 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum208 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24025, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137669) =
      [(24023, 2), (24024, 2), (24025, 2)])

/-- Fully split scalar CSR row 137670, above 274847. -/
theorem row_137670 : ordinaryPi (FullData.A.row (137670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 274847) := ⟨Elkies28.K28Q016.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137670 : Fin 149155) 274847
    Elkies28.K28Q016.datum209.translatedRoot Elkies28.K28Q016.datum210.translatedRoot Elkies28.K28Q016.datum211.translatedRoot
    Elkies28.K28Q016.datum209.exponent Elkies28.K28Q016.datum210.exponent Elkies28.K28Q016.datum211.exponent
    Elkies28.K28Q016.datum209.root Elkies28.K28Q016.datum210.root Elkies28.K28Q016.datum211.root
    24026 24027 24028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum209 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum209 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum209 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum210 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum210 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum210 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum211 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum211 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137670) =
      [(24026, 2), (24027, 2), (24028, 2)])

/-- Fully split scalar CSR row 137671, above 274951. -/
theorem row_137671 : ordinaryPi (FullData.A.row (137671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 274951) := ⟨Elkies28.K28Q016.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137671 : Fin 149155) 274951
    Elkies28.K28Q016.datum217.translatedRoot Elkies28.K28Q016.datum218.translatedRoot Elkies28.K28Q016.datum219.translatedRoot
    Elkies28.K28Q016.datum217.exponent Elkies28.K28Q016.datum218.exponent Elkies28.K28Q016.datum219.exponent
    Elkies28.K28Q016.datum217.root Elkies28.K28Q016.datum218.root Elkies28.K28Q016.datum219.root
    24034 24035 24036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum217 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum217 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum218 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum218 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum218 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum219 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum219 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137671) =
      [(24034, 2), (24035, 2), (24036, 2)])

/-- Fully split scalar CSR row 137672, above 275053. -/
theorem row_137672 : ordinaryPi (FullData.A.row (137672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275053) := ⟨Elkies28.K28Q016.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137672 : Fin 149155) 275053
    Elkies28.K28Q016.datum224.translatedRoot Elkies28.K28Q016.datum225.translatedRoot Elkies28.K28Q016.datum226.translatedRoot
    Elkies28.K28Q016.datum224.exponent Elkies28.K28Q016.datum225.exponent Elkies28.K28Q016.datum226.exponent
    Elkies28.K28Q016.datum224.root Elkies28.K28Q016.datum225.root Elkies28.K28Q016.datum226.root
    24041 24042 24043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum224 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum224 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum225 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum225 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum225 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum226 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum226 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum226 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137672) =
      [(24041, 2), (24042, 2), (24043, 2)])

/-- Fully split scalar CSR row 137673, above 275207. -/
theorem row_137673 : ordinaryPi (FullData.A.row (137673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275207) := ⟨Elkies28.K28Q016.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137673 : Fin 149155) 275207
    Elkies28.K28Q016.datum236.translatedRoot Elkies28.K28Q016.datum237.translatedRoot Elkies28.K28Q016.datum238.translatedRoot
    Elkies28.K28Q016.datum236.exponent Elkies28.K28Q016.datum237.exponent Elkies28.K28Q016.datum238.exponent
    Elkies28.K28Q016.datum236.root Elkies28.K28Q016.datum237.root Elkies28.K28Q016.datum238.root
    24053 24054 24055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum236 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum236 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum237 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum237 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum238 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum238 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137673) =
      [(24053, 2), (24054, 2), (24055, 2)])

/-- Fully split scalar CSR row 137674, above 275269. -/
theorem row_137674 : ordinaryPi (FullData.A.row (137674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275269) := ⟨Elkies28.K28Q016.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137674 : Fin 149155) 275269
    Elkies28.K28Q016.datum241.translatedRoot Elkies28.K28Q016.datum242.translatedRoot Elkies28.K28Q016.datum243.translatedRoot
    Elkies28.K28Q016.datum241.exponent Elkies28.K28Q016.datum242.exponent Elkies28.K28Q016.datum243.exponent
    Elkies28.K28Q016.datum241.root Elkies28.K28Q016.datum242.root Elkies28.K28Q016.datum243.root
    24058 24059 24060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum241 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum241 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum241 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum242 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum242 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum242 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum243 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum243 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum243 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137674) =
      [(24058, 2), (24059, 2), (24060, 2)])

/-- Fully split scalar CSR row 137675, above 275299. -/
theorem row_137675 : ordinaryPi (FullData.A.row (137675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275299) := ⟨Elkies28.K28Q016.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137675 : Fin 149155) 275299
    Elkies28.K28Q016.datum244.translatedRoot Elkies28.K28Q016.datum245.translatedRoot Elkies28.K28Q016.datum246.translatedRoot
    Elkies28.K28Q016.datum244.exponent Elkies28.K28Q016.datum245.exponent Elkies28.K28Q016.datum246.exponent
    Elkies28.K28Q016.datum244.root Elkies28.K28Q016.datum245.root Elkies28.K28Q016.datum246.root
    24061 24062 24063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum244 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum244 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum244 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum245 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum245 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum245 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum246 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum246 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum246 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137675) =
      [(24061, 2), (24062, 2), (24063, 2)])

/-- Fully split scalar CSR row 137676, above 275357. -/
theorem row_137676 : ordinaryPi (FullData.A.row (137676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275357) := ⟨Elkies28.K28Q016.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137676 : Fin 149155) 275357
    Elkies28.K28Q016.datum251.translatedRoot Elkies28.K28Q016.datum252.translatedRoot Elkies28.K28Q016.datum253.translatedRoot
    Elkies28.K28Q016.datum251.exponent Elkies28.K28Q016.datum252.exponent Elkies28.K28Q016.datum253.exponent
    Elkies28.K28Q016.datum251.root Elkies28.K28Q016.datum252.root Elkies28.K28Q016.datum253.root
    24068 24069 24070
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum251 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum251 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum252 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum252 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum253 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum253 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24070, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137676) =
      [(24068, 2), (24069, 2), (24070, 2)])

/-- Fully split scalar CSR row 137677, above 275371. -/
theorem row_137677 : ordinaryPi (FullData.A.row (137677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275371) := ⟨Elkies28.K28Q016.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137677 : Fin 149155) 275371
    Elkies28.K28Q016.datum254.translatedRoot Elkies28.K28Q016.datum255.translatedRoot Elkies28.K28Q016.datum256.translatedRoot
    Elkies28.K28Q016.datum254.exponent Elkies28.K28Q016.datum255.exponent Elkies28.K28Q016.datum256.exponent
    Elkies28.K28Q016.datum254.root Elkies28.K28Q016.datum255.root Elkies28.K28Q016.datum256.root
    24071 24072 24073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum254 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum254 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum255 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum255 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum255 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum256 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum256 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum256 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137677) =
      [(24071, 2), (24072, 2), (24073, 2)])

/-- Fully split scalar CSR row 137678, above 275423. -/
theorem row_137678 : ordinaryPi (FullData.A.row (137678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275423) := ⟨Elkies28.K28Q016.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137678 : Fin 149155) 275423
    Elkies28.K28Q016.datum258.translatedRoot Elkies28.K28Q016.datum259.translatedRoot Elkies28.K28Q016.datum260.translatedRoot
    Elkies28.K28Q016.datum258.exponent Elkies28.K28Q016.datum259.exponent Elkies28.K28Q016.datum260.exponent
    Elkies28.K28Q016.datum258.root Elkies28.K28Q016.datum259.root Elkies28.K28Q016.datum260.root
    24075 24076 24077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum258 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum258 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum258 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum259 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum259 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum259 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum260 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum260 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137678) =
      [(24075, 2), (24076, 2), (24077, 2)])

/-- Fully split scalar CSR row 137679, above 275449. -/
theorem row_137679 : ordinaryPi (FullData.A.row (137679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275449) := ⟨Elkies28.K28Q016.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137679 : Fin 149155) 275449
    Elkies28.K28Q016.datum261.translatedRoot Elkies28.K28Q016.datum262.translatedRoot Elkies28.K28Q016.datum263.translatedRoot
    Elkies28.K28Q016.datum261.exponent Elkies28.K28Q016.datum262.exponent Elkies28.K28Q016.datum263.exponent
    Elkies28.K28Q016.datum261.root Elkies28.K28Q016.datum262.root Elkies28.K28Q016.datum263.root
    24078 24079 24080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum261 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum261 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum262 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum262 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum263 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum263 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137679) =
      [(24078, 2), (24079, 2), (24080, 2)])

/-- Fully split scalar CSR row 137680, above 275459. -/
theorem row_137680 : ordinaryPi (FullData.A.row (137680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275459) := ⟨Elkies28.K28Q016.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137680 : Fin 149155) 275459
    Elkies28.K28Q016.datum264.translatedRoot Elkies28.K28Q016.datum265.translatedRoot Elkies28.K28Q016.datum266.translatedRoot
    Elkies28.K28Q016.datum264.exponent Elkies28.K28Q016.datum265.exponent Elkies28.K28Q016.datum266.exponent
    Elkies28.K28Q016.datum264.root Elkies28.K28Q016.datum265.root Elkies28.K28Q016.datum266.root
    24081 24082 24083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum264 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum264 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum265 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum265 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum266 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum266 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137680) =
      [(24081, 2), (24082, 2), (24083, 2)])

/-- Fully split scalar CSR row 137681, above 275489. -/
theorem row_137681 : ordinaryPi (FullData.A.row (137681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275489) := ⟨Elkies28.K28Q016.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137681 : Fin 149155) 275489
    Elkies28.K28Q016.datum267.translatedRoot Elkies28.K28Q016.datum268.translatedRoot Elkies28.K28Q016.datum269.translatedRoot
    Elkies28.K28Q016.datum267.exponent Elkies28.K28Q016.datum268.exponent Elkies28.K28Q016.datum269.exponent
    Elkies28.K28Q016.datum267.root Elkies28.K28Q016.datum268.root Elkies28.K28Q016.datum269.root
    24084 24085 24086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum267 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum267 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum267 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum268 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum268 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum268 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum269 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum269 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum269 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137681) =
      [(24084, 2), (24085, 2), (24086, 2)])

/-- Fully split scalar CSR row 137682, above 275503. -/
theorem row_137682 : ordinaryPi (FullData.A.row (137682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275503) := ⟨Elkies28.K28Q016.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137682 : Fin 149155) 275503
    Elkies28.K28Q016.datum271.translatedRoot Elkies28.K28Q016.datum272.translatedRoot Elkies28.K28Q016.datum273.translatedRoot
    Elkies28.K28Q016.datum271.exponent Elkies28.K28Q016.datum272.exponent Elkies28.K28Q016.datum273.exponent
    Elkies28.K28Q016.datum271.root Elkies28.K28Q016.datum272.root Elkies28.K28Q016.datum273.root
    24088 24089 24090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum271 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum271 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum271 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum272 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum272 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum272 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum273 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum273 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum273 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137682) =
      [(24088, 2), (24089, 2), (24090, 2)])

/-- Fully split scalar CSR row 137683, above 275573. -/
theorem row_137683 : ordinaryPi (FullData.A.row (137683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275573) := ⟨Elkies28.K28Q016.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137683 : Fin 149155) 275573
    Elkies28.K28Q016.datum276.translatedRoot Elkies28.K28Q016.datum277.translatedRoot Elkies28.K28Q016.datum278.translatedRoot
    Elkies28.K28Q016.datum276.exponent Elkies28.K28Q016.datum277.exponent Elkies28.K28Q016.datum278.exponent
    Elkies28.K28Q016.datum276.root Elkies28.K28Q016.datum277.root Elkies28.K28Q016.datum278.root
    24093 24094 24095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum276 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum276 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum277 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum277 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum278 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum278 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum278 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137683) =
      [(24093, 2), (24094, 2), (24095, 2)])

/-- Fully split scalar CSR row 137684, above 275599. -/
theorem row_137684 : ordinaryPi (FullData.A.row (137684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275599) := ⟨Elkies28.K28Q016.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137684 : Fin 149155) 275599
    Elkies28.K28Q016.datum281.translatedRoot Elkies28.K28Q016.datum282.translatedRoot Elkies28.K28Q016.datum283.translatedRoot
    Elkies28.K28Q016.datum281.exponent Elkies28.K28Q016.datum282.exponent Elkies28.K28Q016.datum283.exponent
    Elkies28.K28Q016.datum281.root Elkies28.K28Q016.datum282.root Elkies28.K28Q016.datum283.root
    24098 24099 24100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum281 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum281 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum281 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum282 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum282 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum282 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum283 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum283 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum283 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137684) =
      [(24098, 2), (24099, 2), (24100, 2)])

/-- Fully split scalar CSR row 137685, above 275699. -/
theorem row_137685 : ordinaryPi (FullData.A.row (137685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275699) := ⟨Elkies28.K28Q016.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137685 : Fin 149155) 275699
    Elkies28.K28Q016.datum288.translatedRoot Elkies28.K28Q016.datum289.translatedRoot Elkies28.K28Q016.datum290.translatedRoot
    Elkies28.K28Q016.datum288.exponent Elkies28.K28Q016.datum289.exponent Elkies28.K28Q016.datum290.exponent
    Elkies28.K28Q016.datum288.root Elkies28.K28Q016.datum289.root Elkies28.K28Q016.datum290.root
    24105 24106 24107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum288 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum288 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum289 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum289 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum290 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum290 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137685) =
      [(24105, 2), (24106, 2), (24107, 2)])

/-- Fully split scalar CSR row 137686, above 275711. -/
theorem row_137686 : ordinaryPi (FullData.A.row (137686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275711) := ⟨Elkies28.K28Q016.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137686 : Fin 149155) 275711
    Elkies28.K28Q016.datum291.translatedRoot Elkies28.K28Q016.datum292.translatedRoot Elkies28.K28Q016.datum293.translatedRoot
    Elkies28.K28Q016.datum291.exponent Elkies28.K28Q016.datum292.exponent Elkies28.K28Q016.datum293.exponent
    Elkies28.K28Q016.datum291.root Elkies28.K28Q016.datum292.root Elkies28.K28Q016.datum293.root
    24108 24109 24110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum291 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum291 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum292 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum292 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum292 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum293 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum293 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum293 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137686) =
      [(24108, 2), (24109, 2), (24110, 2)])

/-- Fully split scalar CSR row 137687, above 275837. -/
theorem row_137687 : ordinaryPi (FullData.A.row (137687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275837) := ⟨Elkies28.K28Q016.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137687 : Fin 149155) 275837
    Elkies28.K28Q016.datum300.translatedRoot Elkies28.K28Q016.datum301.translatedRoot Elkies28.K28Q016.datum302.translatedRoot
    Elkies28.K28Q016.datum300.exponent Elkies28.K28Q016.datum301.exponent Elkies28.K28Q016.datum302.exponent
    Elkies28.K28Q016.datum300.root Elkies28.K28Q016.datum301.root Elkies28.K28Q016.datum302.root
    24117 24118 24119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum300 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum300 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum301 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum301 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum302 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum302 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137687) =
      [(24117, 2), (24118, 2), (24119, 2)])

/-- Fully split scalar CSR row 137688, above 275917. -/
theorem row_137688 : ordinaryPi (FullData.A.row (137688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275917) := ⟨Elkies28.K28Q016.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137688 : Fin 149155) 275917
    Elkies28.K28Q016.datum304.translatedRoot Elkies28.K28Q016.datum305.translatedRoot Elkies28.K28Q016.datum306.translatedRoot
    Elkies28.K28Q016.datum304.exponent Elkies28.K28Q016.datum305.exponent Elkies28.K28Q016.datum306.exponent
    Elkies28.K28Q016.datum304.root Elkies28.K28Q016.datum305.root Elkies28.K28Q016.datum306.root
    24121 24122 24123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum304 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum304 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum304 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum305 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum305 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum306 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum306 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137688) =
      [(24121, 2), (24122, 2), (24123, 2)])

/-- Fully split scalar CSR row 137689, above 275929. -/
theorem row_137689 : ordinaryPi (FullData.A.row (137689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275929) := ⟨Elkies28.K28Q016.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137689 : Fin 149155) 275929
    Elkies28.K28Q016.datum309.translatedRoot Elkies28.K28Q016.datum310.translatedRoot Elkies28.K28Q016.datum311.translatedRoot
    Elkies28.K28Q016.datum309.exponent Elkies28.K28Q016.datum310.exponent Elkies28.K28Q016.datum311.exponent
    Elkies28.K28Q016.datum309.root Elkies28.K28Q016.datum310.root Elkies28.K28Q016.datum311.root
    24126 24127 24128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum309 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum309 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum309 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum310 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum310 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum310 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum311 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum311 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137689) =
      [(24126, 2), (24127, 2), (24128, 2)])

/-- Fully split scalar CSR row 137690, above 275969. -/
theorem row_137690 : ordinaryPi (FullData.A.row (137690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275969) := ⟨Elkies28.K28Q016.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137690 : Fin 149155) 275969
    Elkies28.K28Q016.datum314.translatedRoot Elkies28.K28Q016.datum315.translatedRoot Elkies28.K28Q016.datum316.translatedRoot
    Elkies28.K28Q016.datum314.exponent Elkies28.K28Q016.datum315.exponent Elkies28.K28Q016.datum316.exponent
    Elkies28.K28Q016.datum314.root Elkies28.K28Q016.datum315.root Elkies28.K28Q016.datum316.root
    24131 24132 24133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum314 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum314 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum314 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum315 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum315 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum315 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum316 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum316 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum316 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137690) =
      [(24131, 2), (24132, 2), (24133, 2)])

/-- Fully split scalar CSR row 137691, above 275981. -/
theorem row_137691 : ordinaryPi (FullData.A.row (137691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 275981) := ⟨Elkies28.K28Q016.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137691 : Fin 149155) 275981
    Elkies28.K28Q016.datum317.translatedRoot Elkies28.K28Q016.datum318.translatedRoot Elkies28.K28Q016.datum319.translatedRoot
    Elkies28.K28Q016.datum317.exponent Elkies28.K28Q016.datum318.exponent Elkies28.K28Q016.datum319.exponent
    Elkies28.K28Q016.datum317.root Elkies28.K28Q016.datum318.root Elkies28.K28Q016.datum319.root
    24134 24135 24136
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum317 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum317 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum317 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum318 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum318 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum318 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum319 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum319 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum319 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24136, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137691) =
      [(24134, 2), (24135, 2), (24136, 2)])

/-- Fully split scalar CSR row 137692, above 276019. -/
theorem row_137692 : ordinaryPi (FullData.A.row (137692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 276019) := ⟨Elkies28.K28Q016.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137692 : Fin 149155) 276019
    Elkies28.K28Q016.datum322.translatedRoot Elkies28.K28Q016.datum323.translatedRoot Elkies28.K28Q016.datum324.translatedRoot
    Elkies28.K28Q016.datum322.exponent Elkies28.K28Q016.datum323.exponent Elkies28.K28Q016.datum324.exponent
    Elkies28.K28Q016.datum322.root Elkies28.K28Q016.datum323.root Elkies28.K28Q016.datum324.root
    24139 24140 24141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum322 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum322 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum322 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum323 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum323 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum324 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum324 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum324 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137692) =
      [(24139, 2), (24140, 2), (24141, 2)])

/-- Fully split scalar CSR row 137693, above 276173. -/
theorem row_137693 : ordinaryPi (FullData.A.row (137693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 276173) := ⟨Elkies28.K28Q016.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137693 : Fin 149155) 276173
    Elkies28.K28Q016.datum331.translatedRoot Elkies28.K28Q016.datum332.translatedRoot Elkies28.K28Q016.datum333.translatedRoot
    Elkies28.K28Q016.datum331.exponent Elkies28.K28Q016.datum332.exponent Elkies28.K28Q016.datum333.exponent
    Elkies28.K28Q016.datum331.root Elkies28.K28Q016.datum332.root Elkies28.K28Q016.datum333.root
    24148 24149 24150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum331 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum331 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum331 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum332 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum332 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum332 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum333 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum333 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum333 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137693) =
      [(24148, 2), (24149, 2), (24150, 2)])

/-- Fully split scalar CSR row 137694, above 276323. -/
theorem row_137694 : ordinaryPi (FullData.A.row (137694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 276323) := ⟨Elkies28.K28Q016.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137694 : Fin 149155) 276323
    Elkies28.K28Q016.datum343.translatedRoot Elkies28.K28Q016.datum344.translatedRoot Elkies28.K28Q016.datum345.translatedRoot
    Elkies28.K28Q016.datum343.exponent Elkies28.K28Q016.datum344.exponent Elkies28.K28Q016.datum345.exponent
    Elkies28.K28Q016.datum343.root Elkies28.K28Q016.datum344.root Elkies28.K28Q016.datum345.root
    24160 24161 24162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum343 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum343 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum343 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum344 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum344 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum345 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum345 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137694) =
      [(24160, 2), (24161, 2), (24162, 2)])

/-- Fully split scalar CSR row 137695, above 276557. -/
theorem row_137695 : ordinaryPi (FullData.A.row (137695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 276557) := ⟨Elkies28.K28Q016.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137695 : Fin 149155) 276557
    Elkies28.K28Q016.datum356.translatedRoot Elkies28.K28Q016.datum357.translatedRoot Elkies28.K28Q016.datum358.translatedRoot
    Elkies28.K28Q016.datum356.exponent Elkies28.K28Q016.datum357.exponent Elkies28.K28Q016.datum358.exponent
    Elkies28.K28Q016.datum356.root Elkies28.K28Q016.datum357.root Elkies28.K28Q016.datum358.root
    24173 24174 24175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum356 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum356 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum356 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum357 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum357 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum357 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum358 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum358 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum358 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137695) =
      [(24173, 2), (24174, 2), (24175, 2)])

/-- Fully split scalar CSR row 137696, above 276581. -/
theorem row_137696 : ordinaryPi (FullData.A.row (137696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 276581) := ⟨Elkies28.K28Q016.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137696 : Fin 149155) 276581
    Elkies28.K28Q016.datum359.translatedRoot Elkies28.K28Q016.datum360.translatedRoot Elkies28.K28Q016.datum361.translatedRoot
    Elkies28.K28Q016.datum359.exponent Elkies28.K28Q016.datum360.exponent Elkies28.K28Q016.datum361.exponent
    Elkies28.K28Q016.datum359.root Elkies28.K28Q016.datum360.root Elkies28.K28Q016.datum361.root
    24176 24177 24178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum359 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum359 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum359 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum360 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum360 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum360 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum361 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum361 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum361 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137696) =
      [(24176, 2), (24177, 2), (24178, 2)])

/-- Fully split scalar CSR row 137697, above 276593. -/
theorem row_137697 : ordinaryPi (FullData.A.row (137697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 276593) := ⟨Elkies28.K28Q016.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137697 : Fin 149155) 276593
    Elkies28.K28Q016.datum364.translatedRoot Elkies28.K28Q016.datum365.translatedRoot Elkies28.K28Q016.datum366.translatedRoot
    Elkies28.K28Q016.datum364.exponent Elkies28.K28Q016.datum365.exponent Elkies28.K28Q016.datum366.exponent
    Elkies28.K28Q016.datum364.root Elkies28.K28Q016.datum365.root Elkies28.K28Q016.datum366.root
    24181 24182 24183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum364 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum364 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum365 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum365 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum365 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum366 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum366 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum366 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137697) =
      [(24181, 2), (24182, 2), (24183, 2)])

/-- Fully split scalar CSR row 137698, above 276671. -/
theorem row_137698 : ordinaryPi (FullData.A.row (137698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 276671) := ⟨Elkies28.K28Q016.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137698 : Fin 149155) 276671
    Elkies28.K28Q016.datum368.translatedRoot Elkies28.K28Q016.datum369.translatedRoot Elkies28.K28Q016.datum370.translatedRoot
    Elkies28.K28Q016.datum368.exponent Elkies28.K28Q016.datum369.exponent Elkies28.K28Q016.datum370.exponent
    Elkies28.K28Q016.datum368.root Elkies28.K28Q016.datum369.root Elkies28.K28Q016.datum370.root
    24185 24186 24187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum368 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum368 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum368 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum369 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum369 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum369 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum370 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum370 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum370 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137698) =
      [(24185, 2), (24186, 2), (24187, 2)])

/-- Fully split scalar CSR row 137699, above 276707. -/
theorem row_137699 : ordinaryPi (FullData.A.row (137699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 276707) := ⟨Elkies28.K28Q016.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137699 : Fin 149155) 276707
    Elkies28.K28Q016.datum371.translatedRoot Elkies28.K28Q016.datum372.translatedRoot Elkies28.K28Q016.datum373.translatedRoot
    Elkies28.K28Q016.datum371.exponent Elkies28.K28Q016.datum372.exponent Elkies28.K28Q016.datum373.exponent
    Elkies28.K28Q016.datum371.root Elkies28.K28Q016.datum372.root Elkies28.K28Q016.datum373.root
    24188 24189 24190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum371 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum371 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum371 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum372 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum372 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum372 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum373 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum373 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum373 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137699) =
      [(24188, 2), (24189, 2), (24190, 2)])

/-- Fully split scalar CSR row 137700, above 276781. -/
theorem row_137700 : ordinaryPi (FullData.A.row (137700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 276781) := ⟨Elkies28.K28Q016.datum377.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137700 : Fin 149155) 276781
    Elkies28.K28Q016.datum377.translatedRoot Elkies28.K28Q016.datum378.translatedRoot Elkies28.K28Q016.datum379.translatedRoot
    Elkies28.K28Q016.datum377.exponent Elkies28.K28Q016.datum378.exponent Elkies28.K28Q016.datum379.exponent
    Elkies28.K28Q016.datum377.root Elkies28.K28Q016.datum378.root Elkies28.K28Q016.datum379.root
    24194 24195 24196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum377 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum377 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum377 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum378 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum378 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum378 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum379 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum379 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137700) =
      [(24194, 2), (24195, 2), (24196, 2)])

/-- Fully split scalar CSR row 137701, above 276833. -/
theorem row_137701 : ordinaryPi (FullData.A.row (137701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 276833) := ⟨Elkies28.K28Q016.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137701 : Fin 149155) 276833
    Elkies28.K28Q016.datum381.translatedRoot Elkies28.K28Q016.datum382.translatedRoot Elkies28.K28Q016.datum383.translatedRoot
    Elkies28.K28Q016.datum381.exponent Elkies28.K28Q016.datum382.exponent Elkies28.K28Q016.datum383.exponent
    Elkies28.K28Q016.datum381.root Elkies28.K28Q016.datum382.root Elkies28.K28Q016.datum383.root
    24198 24199 24200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum381 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum381 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum381 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum382 ∈ Elkies28.K28C120.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum382 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum382 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum383 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum383 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum383 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137701) =
      [(24198, 2), (24199, 2), (24200, 2)])

/-- Fully split scalar CSR row 137702, above 276901. -/
theorem row_137702 : ordinaryPi (FullData.A.row (137702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 276901) := ⟨Elkies28.K28Q016.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137702 : Fin 149155) 276901
    Elkies28.K28Q016.datum386.translatedRoot Elkies28.K28Q016.datum387.translatedRoot Elkies28.K28Q016.datum388.translatedRoot
    Elkies28.K28Q016.datum386.exponent Elkies28.K28Q016.datum387.exponent Elkies28.K28Q016.datum388.exponent
    Elkies28.K28Q016.datum386.root Elkies28.K28Q016.datum387.root Elkies28.K28Q016.datum388.root
    24203 24204 24205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum386 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum386 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum386 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum387 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum387 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum387 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum388 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum388 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum388 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137702) =
      [(24203, 2), (24204, 2), (24205, 2)])

/-- Fully split scalar CSR row 137703, above 277063. -/
theorem row_137703 : ordinaryPi (FullData.A.row (137703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 277063) := ⟨Elkies28.K28Q016.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137703 : Fin 149155) 277063
    Elkies28.K28Q016.datum395.translatedRoot Elkies28.K28Q016.datum396.translatedRoot Elkies28.K28Q016.datum397.translatedRoot
    Elkies28.K28Q016.datum395.exponent Elkies28.K28Q016.datum396.exponent Elkies28.K28Q016.datum397.exponent
    Elkies28.K28Q016.datum395.root Elkies28.K28Q016.datum396.root Elkies28.K28Q016.datum397.root
    24212 24213 24214
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum395 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum395 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum395 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum396 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum396 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum397 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum397 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum397 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24214, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137703) =
      [(24212, 2), (24213, 2), (24214, 2)])

/-- Fully split scalar CSR row 137704, above 277099. -/
theorem row_137704 : ordinaryPi (FullData.A.row (137704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 277099) := ⟨Elkies28.K28Q017.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137704 : Fin 149155) 277099
    Elkies28.K28Q017.datum000.translatedRoot Elkies28.K28Q017.datum001.translatedRoot Elkies28.K28Q017.datum002.translatedRoot
    Elkies28.K28Q017.datum000.exponent Elkies28.K28Q017.datum001.exponent Elkies28.K28Q017.datum002.exponent
    Elkies28.K28Q017.datum000.root Elkies28.K28Q017.datum001.root Elkies28.K28Q017.datum002.root
    24217 24218 24219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum000 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum000 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum001 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum001 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum002 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum002 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137704) =
      [(24217, 2), (24218, 2), (24219, 2)])

/-- Fully split scalar CSR row 137705, above 277157. -/
theorem row_137705 : ordinaryPi (FullData.A.row (137705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 277157) := ⟨Elkies28.K28Q017.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137705 : Fin 149155) 277157
    Elkies28.K28Q017.datum003.translatedRoot Elkies28.K28Q017.datum004.translatedRoot Elkies28.K28Q017.datum005.translatedRoot
    Elkies28.K28Q017.datum003.exponent Elkies28.K28Q017.datum004.exponent Elkies28.K28Q017.datum005.exponent
    Elkies28.K28Q017.datum003.root Elkies28.K28Q017.datum004.root Elkies28.K28Q017.datum005.root
    24220 24221 24222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum003 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum003 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum004 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum004 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum005 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum005 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137705) =
      [(24220, 2), (24221, 2), (24222, 2)])

/-- Fully split scalar CSR row 137706, above 277183. -/
theorem row_137706 : ordinaryPi (FullData.A.row (137706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 277183) := ⟨Elkies28.K28Q017.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137706 : Fin 149155) 277183
    Elkies28.K28Q017.datum009.translatedRoot Elkies28.K28Q017.datum010.translatedRoot Elkies28.K28Q017.datum011.translatedRoot
    Elkies28.K28Q017.datum009.exponent Elkies28.K28Q017.datum010.exponent Elkies28.K28Q017.datum011.exponent
    Elkies28.K28Q017.datum009.root Elkies28.K28Q017.datum010.root Elkies28.K28Q017.datum011.root
    24226 24227 24228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum009 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum009 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum010 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum010 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum011 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum011 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137706) =
      [(24226, 2), (24227, 2), (24228, 2)])

/-- Fully split scalar CSR row 137707, above 277427. -/
theorem row_137707 : ordinaryPi (FullData.A.row (137707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 277427) := ⟨Elkies28.K28Q017.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137707 : Fin 149155) 277427
    Elkies28.K28Q017.datum021.translatedRoot Elkies28.K28Q017.datum022.translatedRoot Elkies28.K28Q017.datum023.translatedRoot
    Elkies28.K28Q017.datum021.exponent Elkies28.K28Q017.datum022.exponent Elkies28.K28Q017.datum023.exponent
    Elkies28.K28Q017.datum021.root Elkies28.K28Q017.datum022.root Elkies28.K28Q017.datum023.root
    24238 24239 24240
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum021 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum021 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum022 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum022 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum023 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum023 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24240, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137707) =
      [(24238, 2), (24239, 2), (24240, 2)])

/-- Fully split scalar CSR row 137708, above 277597. -/
theorem row_137708 : ordinaryPi (FullData.A.row (137708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 277597) := ⟨Elkies28.K28Q017.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137708 : Fin 149155) 277597
    Elkies28.K28Q017.datum030.translatedRoot Elkies28.K28Q017.datum031.translatedRoot Elkies28.K28Q017.datum032.translatedRoot
    Elkies28.K28Q017.datum030.exponent Elkies28.K28Q017.datum031.exponent Elkies28.K28Q017.datum032.exponent
    Elkies28.K28Q017.datum030.root Elkies28.K28Q017.datum031.root Elkies28.K28Q017.datum032.root
    24247 24248 24249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum030 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum030 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum031 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum031 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum032 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum032 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137708) =
      [(24247, 2), (24248, 2), (24249, 2)])

/-- Fully split scalar CSR row 137709, above 277793. -/
theorem row_137709 : ordinaryPi (FullData.A.row (137709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 277793) := ⟨Elkies28.K28Q017.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137709 : Fin 149155) 277793
    Elkies28.K28Q017.datum044.translatedRoot Elkies28.K28Q017.datum045.translatedRoot Elkies28.K28Q017.datum046.translatedRoot
    Elkies28.K28Q017.datum044.exponent Elkies28.K28Q017.datum045.exponent Elkies28.K28Q017.datum046.exponent
    Elkies28.K28Q017.datum044.root Elkies28.K28Q017.datum045.root Elkies28.K28Q017.datum046.root
    24261 24262 24263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum044 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum044 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum045 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum045 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum046 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum046 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137709) =
      [(24261, 2), (24262, 2), (24263, 2)])

/-- Fully split scalar CSR row 137710, above 277813. -/
theorem row_137710 : ordinaryPi (FullData.A.row (137710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 277813) := ⟨Elkies28.K28Q017.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137710 : Fin 149155) 277813
    Elkies28.K28Q017.datum047.translatedRoot Elkies28.K28Q017.datum048.translatedRoot Elkies28.K28Q017.datum049.translatedRoot
    Elkies28.K28Q017.datum047.exponent Elkies28.K28Q017.datum048.exponent Elkies28.K28Q017.datum049.exponent
    Elkies28.K28Q017.datum047.root Elkies28.K28Q017.datum048.root Elkies28.K28Q017.datum049.root
    24264 24265 24266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum047 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum047 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum048 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum048 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum049 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum049 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137710) =
      [(24264, 2), (24265, 2), (24266, 2)])

/-- Fully split scalar CSR row 137711, above 277883. -/
theorem row_137711 : ordinaryPi (FullData.A.row (137711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 277883) := ⟨Elkies28.K28Q017.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137711 : Fin 149155) 277883
    Elkies28.K28Q017.datum052.translatedRoot Elkies28.K28Q017.datum053.translatedRoot Elkies28.K28Q017.datum054.translatedRoot
    Elkies28.K28Q017.datum052.exponent Elkies28.K28Q017.datum053.exponent Elkies28.K28Q017.datum054.exponent
    Elkies28.K28Q017.datum052.root Elkies28.K28Q017.datum053.root Elkies28.K28Q017.datum054.root
    24269 24270 24271
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum052 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum052 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum052 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum053 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum053 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum054 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum054 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24271, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137711) =
      [(24269, 2), (24270, 2), (24271, 2)])

/-- Fully split scalar CSR row 137712, above 277999. -/
theorem row_137712 : ordinaryPi (FullData.A.row (137712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 277999) := ⟨Elkies28.K28Q017.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137712 : Fin 149155) 277999
    Elkies28.K28Q017.datum059.translatedRoot Elkies28.K28Q017.datum060.translatedRoot Elkies28.K28Q017.datum061.translatedRoot
    Elkies28.K28Q017.datum059.exponent Elkies28.K28Q017.datum060.exponent Elkies28.K28Q017.datum061.exponent
    Elkies28.K28Q017.datum059.root Elkies28.K28Q017.datum060.root Elkies28.K28Q017.datum061.root
    24276 24277 24278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum059 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum059 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum060 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum060 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum061 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum061 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137712) =
      [(24276, 2), (24277, 2), (24278, 2)])

/-- Fully split scalar CSR row 137713, above 278123. -/
theorem row_137713 : ordinaryPi (FullData.A.row (137713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 278123) := ⟨Elkies28.K28Q017.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137713 : Fin 149155) 278123
    Elkies28.K28Q017.datum069.translatedRoot Elkies28.K28Q017.datum070.translatedRoot Elkies28.K28Q017.datum071.translatedRoot
    Elkies28.K28Q017.datum069.exponent Elkies28.K28Q017.datum070.exponent Elkies28.K28Q017.datum071.exponent
    Elkies28.K28Q017.datum069.root Elkies28.K28Q017.datum070.root Elkies28.K28Q017.datum071.root
    24286 24287 24288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum069 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum069 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum070 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum070 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum071 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum071 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137713) =
      [(24286, 2), (24287, 2), (24288, 2)])

/-- Fully split scalar CSR row 137714, above 278177. -/
theorem row_137714 : ordinaryPi (FullData.A.row (137714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 278177) := ⟨Elkies28.K28Q017.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137714 : Fin 149155) 278177
    Elkies28.K28Q017.datum075.translatedRoot Elkies28.K28Q017.datum076.translatedRoot Elkies28.K28Q017.datum077.translatedRoot
    Elkies28.K28Q017.datum075.exponent Elkies28.K28Q017.datum076.exponent Elkies28.K28Q017.datum077.exponent
    Elkies28.K28Q017.datum075.root Elkies28.K28Q017.datum076.root Elkies28.K28Q017.datum077.root
    24292 24293 24294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum075 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum075 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum076 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum076 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum077 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum077 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137714) =
      [(24292, 2), (24293, 2), (24294, 2)])

/-- Fully split scalar CSR row 137715, above 278261. -/
theorem row_137715 : ordinaryPi (FullData.A.row (137715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 278261) := ⟨Elkies28.K28Q017.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137715 : Fin 149155) 278261
    Elkies28.K28Q017.datum082.translatedRoot Elkies28.K28Q017.datum083.translatedRoot Elkies28.K28Q017.datum084.translatedRoot
    Elkies28.K28Q017.datum082.exponent Elkies28.K28Q017.datum083.exponent Elkies28.K28Q017.datum084.exponent
    Elkies28.K28Q017.datum082.root Elkies28.K28Q017.datum083.root Elkies28.K28Q017.datum084.root
    24299 24300 24301
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum082 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum082 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum083 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum083 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum084 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum084 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24301, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137715) =
      [(24299, 2), (24300, 2), (24301, 2)])

/-- Fully split scalar CSR row 137716, above 278489. -/
theorem row_137716 : ordinaryPi (FullData.A.row (137716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 278489) := ⟨Elkies28.K28Q017.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137716 : Fin 149155) 278489
    Elkies28.K28Q017.datum094.translatedRoot Elkies28.K28Q017.datum095.translatedRoot Elkies28.K28Q017.datum096.translatedRoot
    Elkies28.K28Q017.datum094.exponent Elkies28.K28Q017.datum095.exponent Elkies28.K28Q017.datum096.exponent
    Elkies28.K28Q017.datum094.root Elkies28.K28Q017.datum095.root Elkies28.K28Q017.datum096.root
    24311 24312 24313
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum094 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum094 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum095 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum095 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum096 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum096 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24313, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137716) =
      [(24311, 2), (24312, 2), (24313, 2)])

/-- Fully split scalar CSR row 137717, above 278491. -/
theorem row_137717 : ordinaryPi (FullData.A.row (137717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 278491) := ⟨Elkies28.K28Q017.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137717 : Fin 149155) 278491
    Elkies28.K28Q017.datum097.translatedRoot Elkies28.K28Q017.datum098.translatedRoot Elkies28.K28Q017.datum099.translatedRoot
    Elkies28.K28Q017.datum097.exponent Elkies28.K28Q017.datum098.exponent Elkies28.K28Q017.datum099.exponent
    Elkies28.K28Q017.datum097.root Elkies28.K28Q017.datum098.root Elkies28.K28Q017.datum099.root
    24314 24315 24316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum097 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum097 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum098 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum098 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum099 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum099 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137717) =
      [(24314, 2), (24315, 2), (24316, 2)])

/-- Fully split scalar CSR row 137718, above 278497. -/
theorem row_137718 : ordinaryPi (FullData.A.row (137718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 278497) := ⟨Elkies28.K28Q017.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137718 : Fin 149155) 278497
    Elkies28.K28Q017.datum100.translatedRoot Elkies28.K28Q017.datum101.translatedRoot Elkies28.K28Q017.datum102.translatedRoot
    Elkies28.K28Q017.datum100.exponent Elkies28.K28Q017.datum101.exponent Elkies28.K28Q017.datum102.exponent
    Elkies28.K28Q017.datum100.root Elkies28.K28Q017.datum101.root Elkies28.K28Q017.datum102.root
    24317 24318 24319
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum100 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum100 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum101 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum101 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum102 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum102 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24319, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137718) =
      [(24317, 2), (24318, 2), (24319, 2)])

/-- Fully split scalar CSR row 137719, above 278717. -/
theorem row_137719 : ordinaryPi (FullData.A.row (137719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 278717) := ⟨Elkies28.K28Q017.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137719 : Fin 149155) 278717
    Elkies28.K28Q017.datum117.translatedRoot Elkies28.K28Q017.datum118.translatedRoot Elkies28.K28Q017.datum119.translatedRoot
    Elkies28.K28Q017.datum117.exponent Elkies28.K28Q017.datum118.exponent Elkies28.K28Q017.datum119.exponent
    Elkies28.K28Q017.datum117.root Elkies28.K28Q017.datum118.root Elkies28.K28Q017.datum119.root
    24334 24335 24336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum117 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum117 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum118 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum118 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum119 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum119 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137719) =
      [(24334, 2), (24335, 2), (24336, 2)])

/-- Fully split scalar CSR row 137720, above 278801. -/
theorem row_137720 : ordinaryPi (FullData.A.row (137720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 278801) := ⟨Elkies28.K28Q017.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137720 : Fin 149155) 278801
    Elkies28.K28Q017.datum124.translatedRoot Elkies28.K28Q017.datum125.translatedRoot Elkies28.K28Q017.datum126.translatedRoot
    Elkies28.K28Q017.datum124.exponent Elkies28.K28Q017.datum125.exponent Elkies28.K28Q017.datum126.exponent
    Elkies28.K28Q017.datum124.root Elkies28.K28Q017.datum125.root Elkies28.K28Q017.datum126.root
    24341 24342 24343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum124 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum124 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum125 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum125 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum126 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum126 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137720) =
      [(24341, 2), (24342, 2), (24343, 2)])

/-- Fully split scalar CSR row 137721, above 279023. -/
theorem row_137721 : ordinaryPi (FullData.A.row (137721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 279023) := ⟨Elkies28.K28Q017.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137721 : Fin 149155) 279023
    Elkies28.K28Q017.datum140.translatedRoot Elkies28.K28Q017.datum141.translatedRoot Elkies28.K28Q017.datum142.translatedRoot
    Elkies28.K28Q017.datum140.exponent Elkies28.K28Q017.datum141.exponent Elkies28.K28Q017.datum142.exponent
    Elkies28.K28Q017.datum140.root Elkies28.K28Q017.datum141.root Elkies28.K28Q017.datum142.root
    24357 24358 24359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum140 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum140 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum141 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum141 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum142 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum142 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137721) =
      [(24357, 2), (24358, 2), (24359, 2)])

/-- Fully split scalar CSR row 137722, above 279047. -/
theorem row_137722 : ordinaryPi (FullData.A.row (137722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 279047) := ⟨Elkies28.K28Q017.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137722 : Fin 149155) 279047
    Elkies28.K28Q017.datum144.translatedRoot Elkies28.K28Q017.datum145.translatedRoot Elkies28.K28Q017.datum146.translatedRoot
    Elkies28.K28Q017.datum144.exponent Elkies28.K28Q017.datum145.exponent Elkies28.K28Q017.datum146.exponent
    Elkies28.K28Q017.datum144.root Elkies28.K28Q017.datum145.root Elkies28.K28Q017.datum146.root
    24361 24362 24363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum144 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum144 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum145 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum145 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum146 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum146 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137722) =
      [(24361, 2), (24362, 2), (24363, 2)])

/-- Fully split scalar CSR row 137723, above 279203. -/
theorem row_137723 : ordinaryPi (FullData.A.row (137723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 279203) := ⟨Elkies28.K28Q017.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137723 : Fin 149155) 279203
    Elkies28.K28Q017.datum155.translatedRoot Elkies28.K28Q017.datum156.translatedRoot Elkies28.K28Q017.datum157.translatedRoot
    Elkies28.K28Q017.datum155.exponent Elkies28.K28Q017.datum156.exponent Elkies28.K28Q017.datum157.exponent
    Elkies28.K28Q017.datum155.root Elkies28.K28Q017.datum156.root Elkies28.K28Q017.datum157.root
    24372 24373 24374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum155 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum155 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum156 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum156 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum157 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum157 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137723) =
      [(24372, 2), (24373, 2), (24374, 2)])

/-- Fully split scalar CSR row 137724, above 279211. -/
theorem row_137724 : ordinaryPi (FullData.A.row (137724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 279211) := ⟨Elkies28.K28Q017.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137724 : Fin 149155) 279211
    Elkies28.K28Q017.datum158.translatedRoot Elkies28.K28Q017.datum159.translatedRoot Elkies28.K28Q017.datum160.translatedRoot
    Elkies28.K28Q017.datum158.exponent Elkies28.K28Q017.datum159.exponent Elkies28.K28Q017.datum160.exponent
    Elkies28.K28Q017.datum158.root Elkies28.K28Q017.datum159.root Elkies28.K28Q017.datum160.root
    24375 24376 24377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum158 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum158 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum159 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum159 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum160 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum160 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137724) =
      [(24375, 2), (24376, 2), (24377, 2)])

/-- Fully split scalar CSR row 137725, above 279337. -/
theorem row_137725 : ordinaryPi (FullData.A.row (137725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 279337) := ⟨Elkies28.K28Q017.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137725 : Fin 149155) 279337
    Elkies28.K28Q017.datum165.translatedRoot Elkies28.K28Q017.datum166.translatedRoot Elkies28.K28Q017.datum167.translatedRoot
    Elkies28.K28Q017.datum165.exponent Elkies28.K28Q017.datum166.exponent Elkies28.K28Q017.datum167.exponent
    Elkies28.K28Q017.datum165.root Elkies28.K28Q017.datum166.root Elkies28.K28Q017.datum167.root
    24382 24383 24384
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum165 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum165 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum166 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum166 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum167 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum167 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24384, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137725) =
      [(24382, 2), (24383, 2), (24384, 2)])

/-- Fully split scalar CSR row 137726, above 279353. -/
theorem row_137726 : ordinaryPi (FullData.A.row (137726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 279353) := ⟨Elkies28.K28Q017.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137726 : Fin 149155) 279353
    Elkies28.K28Q017.datum168.translatedRoot Elkies28.K28Q017.datum169.translatedRoot Elkies28.K28Q017.datum170.translatedRoot
    Elkies28.K28Q017.datum168.exponent Elkies28.K28Q017.datum169.exponent Elkies28.K28Q017.datum170.exponent
    Elkies28.K28Q017.datum168.root Elkies28.K28Q017.datum169.root Elkies28.K28Q017.datum170.root
    24385 24386 24387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum168 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum168 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum169 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum169 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum170 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum170 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137726) =
      [(24385, 2), (24386, 2), (24387, 2)])

/-- Fully split scalar CSR row 137727, above 279407. -/
theorem row_137727 : ordinaryPi (FullData.A.row (137727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 279407) := ⟨Elkies28.K28Q017.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137727 : Fin 149155) 279407
    Elkies28.K28Q017.datum171.translatedRoot Elkies28.K28Q017.datum172.translatedRoot Elkies28.K28Q017.datum173.translatedRoot
    Elkies28.K28Q017.datum171.exponent Elkies28.K28Q017.datum172.exponent Elkies28.K28Q017.datum173.exponent
    Elkies28.K28Q017.datum171.root Elkies28.K28Q017.datum172.root Elkies28.K28Q017.datum173.root
    24388 24389 24390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum171 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum171 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum172 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum172 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum173 ∈ Elkies28.K28C121.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum173 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137727) =
      [(24388, 2), (24389, 2), (24390, 2)])

/-- Fully split scalar CSR row 137728, above 279583. -/
theorem row_137728 : ordinaryPi (FullData.A.row (137728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 279583) := ⟨Elkies28.K28Q017.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137728 : Fin 149155) 279583
    Elkies28.K28Q017.datum184.translatedRoot Elkies28.K28Q017.datum185.translatedRoot Elkies28.K28Q017.datum186.translatedRoot
    Elkies28.K28Q017.datum184.exponent Elkies28.K28Q017.datum185.exponent Elkies28.K28Q017.datum186.exponent
    Elkies28.K28Q017.datum184.root Elkies28.K28Q017.datum185.root Elkies28.K28Q017.datum186.root
    24401 24402 24403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum184 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum184 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum185 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum185 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum186 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum186 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137728) =
      [(24401, 2), (24402, 2), (24403, 2)])

/-- Fully split scalar CSR row 137729, above 279823. -/
theorem row_137729 : ordinaryPi (FullData.A.row (137729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 279823) := ⟨Elkies28.K28Q017.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137729 : Fin 149155) 279823
    Elkies28.K28Q017.datum198.translatedRoot Elkies28.K28Q017.datum199.translatedRoot Elkies28.K28Q017.datum200.translatedRoot
    Elkies28.K28Q017.datum198.exponent Elkies28.K28Q017.datum199.exponent Elkies28.K28Q017.datum200.exponent
    Elkies28.K28Q017.datum198.root Elkies28.K28Q017.datum199.root Elkies28.K28Q017.datum200.root
    24415 24416 24417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum198 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum198 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum199 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum199 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum200 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum200 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum200 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137729) =
      [(24415, 2), (24416, 2), (24417, 2)])

/-- Fully split scalar CSR row 137730, above 280069. -/
theorem row_137730 : ordinaryPi (FullData.A.row (137730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280069) := ⟨Elkies28.K28Q017.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137730 : Fin 149155) 280069
    Elkies28.K28Q017.datum213.translatedRoot Elkies28.K28Q017.datum214.translatedRoot Elkies28.K28Q017.datum215.translatedRoot
    Elkies28.K28Q017.datum213.exponent Elkies28.K28Q017.datum214.exponent Elkies28.K28Q017.datum215.exponent
    Elkies28.K28Q017.datum213.root Elkies28.K28Q017.datum214.root Elkies28.K28Q017.datum215.root
    24430 24431 24432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum213 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum213 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum213 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum214 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum214 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum215 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum215 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137730) =
      [(24430, 2), (24431, 2), (24432, 2)])

/-- Fully split scalar CSR row 137731, above 280097. -/
theorem row_137731 : ordinaryPi (FullData.A.row (137731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280097) := ⟨Elkies28.K28Q017.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137731 : Fin 149155) 280097
    Elkies28.K28Q017.datum216.translatedRoot Elkies28.K28Q017.datum217.translatedRoot Elkies28.K28Q017.datum218.translatedRoot
    Elkies28.K28Q017.datum216.exponent Elkies28.K28Q017.datum217.exponent Elkies28.K28Q017.datum218.exponent
    Elkies28.K28Q017.datum216.root Elkies28.K28Q017.datum217.root Elkies28.K28Q017.datum218.root
    24433 24434 24435
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum216 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum216 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum217 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum217 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum218 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum218 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum218 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24435, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137731) =
      [(24433, 2), (24434, 2), (24435, 2)])

/-- Fully split scalar CSR row 137732, above 280099. -/
theorem row_137732 : ordinaryPi (FullData.A.row (137732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280099) := ⟨Elkies28.K28Q017.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137732 : Fin 149155) 280099
    Elkies28.K28Q017.datum219.translatedRoot Elkies28.K28Q017.datum220.translatedRoot Elkies28.K28Q017.datum221.translatedRoot
    Elkies28.K28Q017.datum219.exponent Elkies28.K28Q017.datum220.exponent Elkies28.K28Q017.datum221.exponent
    Elkies28.K28Q017.datum219.root Elkies28.K28Q017.datum220.root Elkies28.K28Q017.datum221.root
    24436 24437 24438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum219 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum219 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum220 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum220 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum220 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum221 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum221 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum221 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137732) =
      [(24436, 2), (24437, 2), (24438, 2)])

/-- Fully split scalar CSR row 137733, above 280103. -/
theorem row_137733 : ordinaryPi (FullData.A.row (137733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280103) := ⟨Elkies28.K28Q017.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137733 : Fin 149155) 280103
    Elkies28.K28Q017.datum222.translatedRoot Elkies28.K28Q017.datum223.translatedRoot Elkies28.K28Q017.datum224.translatedRoot
    Elkies28.K28Q017.datum222.exponent Elkies28.K28Q017.datum223.exponent Elkies28.K28Q017.datum224.exponent
    Elkies28.K28Q017.datum222.root Elkies28.K28Q017.datum223.root Elkies28.K28Q017.datum224.root
    24439 24440 24441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum222 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum222 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum222 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum223 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum223 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum224 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum224 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137733) =
      [(24439, 2), (24440, 2), (24441, 2)])

/-- Fully split scalar CSR row 137734, above 280183. -/
theorem row_137734 : ordinaryPi (FullData.A.row (137734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280183) := ⟨Elkies28.K28Q017.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137734 : Fin 149155) 280183
    Elkies28.K28Q017.datum227.translatedRoot Elkies28.K28Q017.datum228.translatedRoot Elkies28.K28Q017.datum229.translatedRoot
    Elkies28.K28Q017.datum227.exponent Elkies28.K28Q017.datum228.exponent Elkies28.K28Q017.datum229.exponent
    Elkies28.K28Q017.datum227.root Elkies28.K28Q017.datum228.root Elkies28.K28Q017.datum229.root
    24444 24445 24446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum227 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum227 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum227 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum228 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum228 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum228 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum229 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum229 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum229 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137734) =
      [(24444, 2), (24445, 2), (24446, 2)])

/-- Fully split scalar CSR row 137735, above 280207. -/
theorem row_137735 : ordinaryPi (FullData.A.row (137735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280207) := ⟨Elkies28.K28Q017.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137735 : Fin 149155) 280207
    Elkies28.K28Q017.datum231.translatedRoot Elkies28.K28Q017.datum232.translatedRoot Elkies28.K28Q017.datum233.translatedRoot
    Elkies28.K28Q017.datum231.exponent Elkies28.K28Q017.datum232.exponent Elkies28.K28Q017.datum233.exponent
    Elkies28.K28Q017.datum231.root Elkies28.K28Q017.datum232.root Elkies28.K28Q017.datum233.root
    24448 24449 24450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum231 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum231 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum231 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum232 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum232 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum233 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum233 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum233 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137735) =
      [(24448, 2), (24449, 2), (24450, 2)])

/-- Fully split scalar CSR row 137736, above 280219. -/
theorem row_137736 : ordinaryPi (FullData.A.row (137736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280219) := ⟨Elkies28.K28Q017.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137736 : Fin 149155) 280219
    Elkies28.K28Q017.datum234.translatedRoot Elkies28.K28Q017.datum235.translatedRoot Elkies28.K28Q017.datum236.translatedRoot
    Elkies28.K28Q017.datum234.exponent Elkies28.K28Q017.datum235.exponent Elkies28.K28Q017.datum236.exponent
    Elkies28.K28Q017.datum234.root Elkies28.K28Q017.datum235.root Elkies28.K28Q017.datum236.root
    24451 24452 24453
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum234 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum234 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum234 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum235 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum235 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum235 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum236 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum236 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24453, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137736) =
      [(24451, 2), (24452, 2), (24453, 2)])

/-- Fully split scalar CSR row 137737, above 280229. -/
theorem row_137737 : ordinaryPi (FullData.A.row (137737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280229) := ⟨Elkies28.K28Q017.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137737 : Fin 149155) 280229
    Elkies28.K28Q017.datum237.translatedRoot Elkies28.K28Q017.datum238.translatedRoot Elkies28.K28Q017.datum239.translatedRoot
    Elkies28.K28Q017.datum237.exponent Elkies28.K28Q017.datum238.exponent Elkies28.K28Q017.datum239.exponent
    Elkies28.K28Q017.datum237.root Elkies28.K28Q017.datum238.root Elkies28.K28Q017.datum239.root
    24454 24455 24456
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum237 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum237 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum238 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum238 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum239 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum239 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum239 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24456, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137737) =
      [(24454, 2), (24455, 2), (24456, 2)])

/-- Fully split scalar CSR row 137738, above 280537. -/
theorem row_137738 : ordinaryPi (FullData.A.row (137738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280537) := ⟨Elkies28.K28Q017.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137738 : Fin 149155) 280537
    Elkies28.K28Q017.datum253.translatedRoot Elkies28.K28Q017.datum254.translatedRoot Elkies28.K28Q017.datum255.translatedRoot
    Elkies28.K28Q017.datum253.exponent Elkies28.K28Q017.datum254.exponent Elkies28.K28Q017.datum255.exponent
    Elkies28.K28Q017.datum253.root Elkies28.K28Q017.datum254.root Elkies28.K28Q017.datum255.root
    24470 24471 24472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum253 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum253 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum254 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum254 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum255 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum255 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum255 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137738) =
      [(24470, 2), (24471, 2), (24472, 2)])

/-- Fully split scalar CSR row 137739, above 280583. -/
theorem row_137739 : ordinaryPi (FullData.A.row (137739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280583) := ⟨Elkies28.K28Q017.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137739 : Fin 149155) 280583
    Elkies28.K28Q017.datum256.translatedRoot Elkies28.K28Q017.datum257.translatedRoot Elkies28.K28Q017.datum258.translatedRoot
    Elkies28.K28Q017.datum256.exponent Elkies28.K28Q017.datum257.exponent Elkies28.K28Q017.datum258.exponent
    Elkies28.K28Q017.datum256.root Elkies28.K28Q017.datum257.root Elkies28.K28Q017.datum258.root
    24473 24474 24475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum256 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum256 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum256 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum257 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum257 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum257 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum258 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum258 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum258 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137739) =
      [(24473, 2), (24474, 2), (24475, 2)])

/-- Fully split scalar CSR row 137740, above 280603. -/
theorem row_137740 : ordinaryPi (FullData.A.row (137740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280603) := ⟨Elkies28.K28Q017.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137740 : Fin 149155) 280603
    Elkies28.K28Q017.datum261.translatedRoot Elkies28.K28Q017.datum262.translatedRoot Elkies28.K28Q017.datum263.translatedRoot
    Elkies28.K28Q017.datum261.exponent Elkies28.K28Q017.datum262.exponent Elkies28.K28Q017.datum263.exponent
    Elkies28.K28Q017.datum261.root Elkies28.K28Q017.datum262.root Elkies28.K28Q017.datum263.root
    24478 24479 24480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum261 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum261 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum262 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum262 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum263 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum263 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137740) =
      [(24478, 2), (24479, 2), (24480, 2)])

/-- Fully split scalar CSR row 137741, above 280967. -/
theorem row_137741 : ordinaryPi (FullData.A.row (137741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 280967) := ⟨Elkies28.K28Q017.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137741 : Fin 149155) 280967
    Elkies28.K28Q017.datum293.translatedRoot Elkies28.K28Q017.datum294.translatedRoot Elkies28.K28Q017.datum295.translatedRoot
    Elkies28.K28Q017.datum293.exponent Elkies28.K28Q017.datum294.exponent Elkies28.K28Q017.datum295.exponent
    Elkies28.K28Q017.datum293.root Elkies28.K28Q017.datum294.root Elkies28.K28Q017.datum295.root
    24510 24511 24512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum293 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum293 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum293 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum294 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum294 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum294 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum295 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum295 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum295 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137741) =
      [(24510, 2), (24511, 2), (24512, 2)])

/-- Fully split scalar CSR row 137742, above 281053. -/
theorem row_137742 : ordinaryPi (FullData.A.row (137742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281053) := ⟨Elkies28.K28Q017.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137742 : Fin 149155) 281053
    Elkies28.K28Q017.datum298.translatedRoot Elkies28.K28Q017.datum299.translatedRoot Elkies28.K28Q017.datum300.translatedRoot
    Elkies28.K28Q017.datum298.exponent Elkies28.K28Q017.datum299.exponent Elkies28.K28Q017.datum300.exponent
    Elkies28.K28Q017.datum298.root Elkies28.K28Q017.datum299.root Elkies28.K28Q017.datum300.root
    24515 24516 24517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum298 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum298 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum299 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum299 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum300 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum300 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137742) =
      [(24515, 2), (24516, 2), (24517, 2)])

/-- Fully split scalar CSR row 137743, above 281153. -/
theorem row_137743 : ordinaryPi (FullData.A.row (137743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281153) := ⟨Elkies28.K28Q017.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137743 : Fin 149155) 281153
    Elkies28.K28Q017.datum304.translatedRoot Elkies28.K28Q017.datum305.translatedRoot Elkies28.K28Q017.datum306.translatedRoot
    Elkies28.K28Q017.datum304.exponent Elkies28.K28Q017.datum305.exponent Elkies28.K28Q017.datum306.exponent
    Elkies28.K28Q017.datum304.root Elkies28.K28Q017.datum305.root Elkies28.K28Q017.datum306.root
    24521 24522 24523
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum304 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum304 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum304 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum305 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum305 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum306 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum306 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24523, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137743) =
      [(24521, 2), (24522, 2), (24523, 2)])

/-- Fully split scalar CSR row 137744, above 281297. -/
theorem row_137744 : ordinaryPi (FullData.A.row (137744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281297) := ⟨Elkies28.K28Q017.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137744 : Fin 149155) 281297
    Elkies28.K28Q017.datum313.translatedRoot Elkies28.K28Q017.datum314.translatedRoot Elkies28.K28Q017.datum315.translatedRoot
    Elkies28.K28Q017.datum313.exponent Elkies28.K28Q017.datum314.exponent Elkies28.K28Q017.datum315.exponent
    Elkies28.K28Q017.datum313.root Elkies28.K28Q017.datum314.root Elkies28.K28Q017.datum315.root
    24530 24531 24532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum313 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum313 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum313 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum314 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum314 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum314 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum315 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum315 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum315 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137744) =
      [(24530, 2), (24531, 2), (24532, 2)])

/-- Fully split scalar CSR row 137745, above 281327. -/
theorem row_137745 : ordinaryPi (FullData.A.row (137745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281327) := ⟨Elkies28.K28Q017.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137745 : Fin 149155) 281327
    Elkies28.K28Q017.datum318.translatedRoot Elkies28.K28Q017.datum319.translatedRoot Elkies28.K28Q017.datum320.translatedRoot
    Elkies28.K28Q017.datum318.exponent Elkies28.K28Q017.datum319.exponent Elkies28.K28Q017.datum320.exponent
    Elkies28.K28Q017.datum318.root Elkies28.K28Q017.datum319.root Elkies28.K28Q017.datum320.root
    24535 24536 24537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum318 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum318 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum318 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum319 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum319 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum319 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum320 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum320 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum320 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137745) =
      [(24535, 2), (24536, 2), (24537, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
