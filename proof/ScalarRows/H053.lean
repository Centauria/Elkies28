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
/-- Fully split scalar CSR row 138946, above 374953. -/
theorem row_138946 : ordinaryPi (FullData.A.row (138946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 374953) := ⟨Elkies28.K28Q036.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138946 : Fin 149155) 374953
    Elkies28.K28Q036.datum050.translatedRoot Elkies28.K28Q036.datum051.translatedRoot Elkies28.K28Q036.datum052.translatedRoot
    Elkies28.K28Q036.datum050.exponent Elkies28.K28Q036.datum051.exponent Elkies28.K28Q036.datum052.exponent
    Elkies28.K28Q036.datum050.root Elkies28.K28Q036.datum051.root Elkies28.K28Q036.datum052.root
    31867 31868 31869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum050 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum050 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum051 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum051 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum052 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum052 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138946) =
      [(31867, 2), (31868, 2), (31869, 2)])

/-- Fully split scalar CSR row 138947, above 375029. -/
theorem row_138947 : ordinaryPi (FullData.A.row (138947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375029) := ⟨Elkies28.K28Q036.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138947 : Fin 149155) 375029
    Elkies28.K28Q036.datum057.translatedRoot Elkies28.K28Q036.datum058.translatedRoot Elkies28.K28Q036.datum059.translatedRoot
    Elkies28.K28Q036.datum057.exponent Elkies28.K28Q036.datum058.exponent Elkies28.K28Q036.datum059.exponent
    Elkies28.K28Q036.datum057.root Elkies28.K28Q036.datum058.root Elkies28.K28Q036.datum059.root
    31874 31875 31876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum057 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum057 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum058 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum058 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum059 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum059 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138947) =
      [(31874, 2), (31875, 2), (31876, 2)])

/-- Fully split scalar CSR row 138948, above 375103. -/
theorem row_138948 : ordinaryPi (FullData.A.row (138948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375103) := ⟨Elkies28.K28Q036.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138948 : Fin 149155) 375103
    Elkies28.K28Q036.datum063.translatedRoot Elkies28.K28Q036.datum064.translatedRoot Elkies28.K28Q036.datum065.translatedRoot
    Elkies28.K28Q036.datum063.exponent Elkies28.K28Q036.datum064.exponent Elkies28.K28Q036.datum065.exponent
    Elkies28.K28Q036.datum063.root Elkies28.K28Q036.datum064.root Elkies28.K28Q036.datum065.root
    31880 31881 31882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum063 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum063 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum064 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum064 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum065 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum065 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138948) =
      [(31880, 2), (31881, 2), (31882, 2)])

/-- Fully split scalar CSR row 138949, above 375367. -/
theorem row_138949 : ordinaryPi (FullData.A.row (138949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375367) := ⟨Elkies28.K28Q036.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138949 : Fin 149155) 375367
    Elkies28.K28Q036.datum077.translatedRoot Elkies28.K28Q036.datum078.translatedRoot Elkies28.K28Q036.datum079.translatedRoot
    Elkies28.K28Q036.datum077.exponent Elkies28.K28Q036.datum078.exponent Elkies28.K28Q036.datum079.exponent
    Elkies28.K28Q036.datum077.root Elkies28.K28Q036.datum078.root Elkies28.K28Q036.datum079.root
    31894 31895 31896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum077 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum077 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum078 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum078 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum079 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum079 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138949) =
      [(31894, 2), (31895, 2), (31896, 2)])

/-- Fully split scalar CSR row 138950, above 375407. -/
theorem row_138950 : ordinaryPi (FullData.A.row (138950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375407) := ⟨Elkies28.K28Q036.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138950 : Fin 149155) 375407
    Elkies28.K28Q036.datum083.translatedRoot Elkies28.K28Q036.datum084.translatedRoot Elkies28.K28Q036.datum085.translatedRoot
    Elkies28.K28Q036.datum083.exponent Elkies28.K28Q036.datum084.exponent Elkies28.K28Q036.datum085.exponent
    Elkies28.K28Q036.datum083.root Elkies28.K28Q036.datum084.root Elkies28.K28Q036.datum085.root
    31900 31901 31902
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum083 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum083 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum084 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum084 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum085 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum085 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31902, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138950) =
      [(31900, 2), (31901, 2), (31902, 2)])

/-- Fully split scalar CSR row 138951, above 375523. -/
theorem row_138951 : ordinaryPi (FullData.A.row (138951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375523) := ⟨Elkies28.K28Q036.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138951 : Fin 149155) 375523
    Elkies28.K28Q036.datum092.translatedRoot Elkies28.K28Q036.datum093.translatedRoot Elkies28.K28Q036.datum094.translatedRoot
    Elkies28.K28Q036.datum092.exponent Elkies28.K28Q036.datum093.exponent Elkies28.K28Q036.datum094.exponent
    Elkies28.K28Q036.datum092.root Elkies28.K28Q036.datum093.root Elkies28.K28Q036.datum094.root
    31909 31910 31911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum092 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum092 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum093 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum093 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum094 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum094 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138951) =
      [(31909, 2), (31910, 2), (31911, 2)])

/-- Fully split scalar CSR row 138952, above 375527. -/
theorem row_138952 : ordinaryPi (FullData.A.row (138952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375527) := ⟨Elkies28.K28Q036.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138952 : Fin 149155) 375527
    Elkies28.K28Q036.datum095.translatedRoot Elkies28.K28Q036.datum096.translatedRoot Elkies28.K28Q036.datum097.translatedRoot
    Elkies28.K28Q036.datum095.exponent Elkies28.K28Q036.datum096.exponent Elkies28.K28Q036.datum097.exponent
    Elkies28.K28Q036.datum095.root Elkies28.K28Q036.datum096.root Elkies28.K28Q036.datum097.root
    31912 31913 31914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum095 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum095 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum096 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum096 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum097 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum097 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138952) =
      [(31912, 2), (31913, 2), (31914, 2)])

/-- Fully split scalar CSR row 138953, above 375553. -/
theorem row_138953 : ordinaryPi (FullData.A.row (138953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375553) := ⟨Elkies28.K28Q036.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138953 : Fin 149155) 375553
    Elkies28.K28Q036.datum099.translatedRoot Elkies28.K28Q036.datum100.translatedRoot Elkies28.K28Q036.datum101.translatedRoot
    Elkies28.K28Q036.datum099.exponent Elkies28.K28Q036.datum100.exponent Elkies28.K28Q036.datum101.exponent
    Elkies28.K28Q036.datum099.root Elkies28.K28Q036.datum100.root Elkies28.K28Q036.datum101.root
    31916 31917 31918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum099 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum099 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum100 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum100 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum101 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum101 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138953) =
      [(31916, 2), (31917, 2), (31918, 2)])

/-- Fully split scalar CSR row 138954, above 375643. -/
theorem row_138954 : ordinaryPi (FullData.A.row (138954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375643) := ⟨Elkies28.K28Q036.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138954 : Fin 149155) 375643
    Elkies28.K28Q036.datum108.translatedRoot Elkies28.K28Q036.datum109.translatedRoot Elkies28.K28Q036.datum110.translatedRoot
    Elkies28.K28Q036.datum108.exponent Elkies28.K28Q036.datum109.exponent Elkies28.K28Q036.datum110.exponent
    Elkies28.K28Q036.datum108.root Elkies28.K28Q036.datum109.root Elkies28.K28Q036.datum110.root
    31925 31926 31927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum108 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum108 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum109 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum109 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum110 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum110 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138954) =
      [(31925, 2), (31926, 2), (31927, 2)])

/-- Fully split scalar CSR row 138955, above 375667. -/
theorem row_138955 : ordinaryPi (FullData.A.row (138955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375667) := ⟨Elkies28.K28Q036.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138955 : Fin 149155) 375667
    Elkies28.K28Q036.datum112.translatedRoot Elkies28.K28Q036.datum113.translatedRoot Elkies28.K28Q036.datum114.translatedRoot
    Elkies28.K28Q036.datum112.exponent Elkies28.K28Q036.datum113.exponent Elkies28.K28Q036.datum114.exponent
    Elkies28.K28Q036.datum112.root Elkies28.K28Q036.datum113.root Elkies28.K28Q036.datum114.root
    31929 31930 31931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum112 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum112 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum113 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum113 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum114 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum114 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138955) =
      [(31929, 2), (31930, 2), (31931, 2)])

/-- Fully split scalar CSR row 138956, above 375709. -/
theorem row_138956 : ordinaryPi (FullData.A.row (138956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375709) := ⟨Elkies28.K28Q036.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138956 : Fin 149155) 375709
    Elkies28.K28Q036.datum117.translatedRoot Elkies28.K28Q036.datum118.translatedRoot Elkies28.K28Q036.datum119.translatedRoot
    Elkies28.K28Q036.datum117.exponent Elkies28.K28Q036.datum118.exponent Elkies28.K28Q036.datum119.exponent
    Elkies28.K28Q036.datum117.root Elkies28.K28Q036.datum118.root Elkies28.K28Q036.datum119.root
    31934 31935 31936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum117 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum117 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum117 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum118 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum118 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum118 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum119 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum119 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum119 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138956) =
      [(31934, 2), (31935, 2), (31936, 2)])

/-- Fully split scalar CSR row 138957, above 375773. -/
theorem row_138957 : ordinaryPi (FullData.A.row (138957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375773) := ⟨Elkies28.K28Q036.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138957 : Fin 149155) 375773
    Elkies28.K28Q036.datum123.translatedRoot Elkies28.K28Q036.datum124.translatedRoot Elkies28.K28Q036.datum125.translatedRoot
    Elkies28.K28Q036.datum123.exponent Elkies28.K28Q036.datum124.exponent Elkies28.K28Q036.datum125.exponent
    Elkies28.K28Q036.datum123.root Elkies28.K28Q036.datum124.root Elkies28.K28Q036.datum125.root
    31940 31941 31942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum123 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum123 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum124 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum124 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum125 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum125 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138957) =
      [(31940, 2), (31941, 2), (31942, 2)])

/-- Fully split scalar CSR row 138958, above 375833. -/
theorem row_138958 : ordinaryPi (FullData.A.row (138958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375833) := ⟨Elkies28.K28Q036.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138958 : Fin 149155) 375833
    Elkies28.K28Q036.datum129.translatedRoot Elkies28.K28Q036.datum130.translatedRoot Elkies28.K28Q036.datum131.translatedRoot
    Elkies28.K28Q036.datum129.exponent Elkies28.K28Q036.datum130.exponent Elkies28.K28Q036.datum131.exponent
    Elkies28.K28Q036.datum129.root Elkies28.K28Q036.datum130.root Elkies28.K28Q036.datum131.root
    31946 31947 31948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum129 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum129 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum130 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum130 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum130 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum131 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum131 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138958) =
      [(31946, 2), (31947, 2), (31948, 2)])

/-- Fully split scalar CSR row 138959, above 375923. -/
theorem row_138959 : ordinaryPi (FullData.A.row (138959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 375923) := ⟨Elkies28.K28Q036.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138959 : Fin 149155) 375923
    Elkies28.K28Q036.datum134.translatedRoot Elkies28.K28Q036.datum135.translatedRoot Elkies28.K28Q036.datum136.translatedRoot
    Elkies28.K28Q036.datum134.exponent Elkies28.K28Q036.datum135.exponent Elkies28.K28Q036.datum136.exponent
    Elkies28.K28Q036.datum134.root Elkies28.K28Q036.datum135.root Elkies28.K28Q036.datum136.root
    31951 31952 31953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum134 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum134 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum134 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum135 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum135 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum136 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum136 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138959) =
      [(31951, 2), (31952, 2), (31953, 2)])

/-- Fully split scalar CSR row 138960, above 376049. -/
theorem row_138960 : ordinaryPi (FullData.A.row (138960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 376049) := ⟨Elkies28.K28Q036.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138960 : Fin 149155) 376049
    Elkies28.K28Q036.datum142.translatedRoot Elkies28.K28Q036.datum143.translatedRoot Elkies28.K28Q036.datum144.translatedRoot
    Elkies28.K28Q036.datum142.exponent Elkies28.K28Q036.datum143.exponent Elkies28.K28Q036.datum144.exponent
    Elkies28.K28Q036.datum142.root Elkies28.K28Q036.datum143.root Elkies28.K28Q036.datum144.root
    31959 31960 31961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum142 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum142 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum143 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum143 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum143 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum144 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum144 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138960) =
      [(31959, 2), (31960, 2), (31961, 2)])

/-- Fully split scalar CSR row 138961, above 376171. -/
theorem row_138961 : ordinaryPi (FullData.A.row (138961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 376171) := ⟨Elkies28.K28Q036.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138961 : Fin 149155) 376171
    Elkies28.K28Q036.datum150.translatedRoot Elkies28.K28Q036.datum151.translatedRoot Elkies28.K28Q036.datum152.translatedRoot
    Elkies28.K28Q036.datum150.exponent Elkies28.K28Q036.datum151.exponent Elkies28.K28Q036.datum152.exponent
    Elkies28.K28Q036.datum150.root Elkies28.K28Q036.datum151.root Elkies28.K28Q036.datum152.root
    31967 31968 31969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum150 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum150 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum151 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum151 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum152 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum152 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138961) =
      [(31967, 2), (31968, 2), (31969, 2)])

/-- Fully split scalar CSR row 138962, above 376199. -/
theorem row_138962 : ordinaryPi (FullData.A.row (138962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 376199) := ⟨Elkies28.K28Q036.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138962 : Fin 149155) 376199
    Elkies28.K28Q036.datum154.translatedRoot Elkies28.K28Q036.datum155.translatedRoot Elkies28.K28Q036.datum156.translatedRoot
    Elkies28.K28Q036.datum154.exponent Elkies28.K28Q036.datum155.exponent Elkies28.K28Q036.datum156.exponent
    Elkies28.K28Q036.datum154.root Elkies28.K28Q036.datum155.root Elkies28.K28Q036.datum156.root
    31971 31972 31973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum154 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum154 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum155 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum155 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum156 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum156 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138962) =
      [(31971, 2), (31972, 2), (31973, 2)])

/-- Fully split scalar CSR row 138963, above 376291. -/
theorem row_138963 : ordinaryPi (FullData.A.row (138963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 376291) := ⟨Elkies28.K28Q036.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138963 : Fin 149155) 376291
    Elkies28.K28Q036.datum158.translatedRoot Elkies28.K28Q036.datum159.translatedRoot Elkies28.K28Q036.datum160.translatedRoot
    Elkies28.K28Q036.datum158.exponent Elkies28.K28Q036.datum159.exponent Elkies28.K28Q036.datum160.exponent
    Elkies28.K28Q036.datum158.root Elkies28.K28Q036.datum159.root Elkies28.K28Q036.datum160.root
    31975 31976 31977
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum158 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum158 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum159 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum159 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum160 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum160 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31977, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138963) =
      [(31975, 2), (31976, 2), (31977, 2)])

/-- Fully split scalar CSR row 138964, above 376373. -/
theorem row_138964 : ordinaryPi (FullData.A.row (138964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 376373) := ⟨Elkies28.K28Q036.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138964 : Fin 149155) 376373
    Elkies28.K28Q036.datum163.translatedRoot Elkies28.K28Q036.datum164.translatedRoot Elkies28.K28Q036.datum165.translatedRoot
    Elkies28.K28Q036.datum163.exponent Elkies28.K28Q036.datum164.exponent Elkies28.K28Q036.datum165.exponent
    Elkies28.K28Q036.datum163.root Elkies28.K28Q036.datum164.root Elkies28.K28Q036.datum165.root
    31980 31981 31982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum163 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum163 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum164 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum164 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum165 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum165 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138964) =
      [(31980, 2), (31981, 2), (31982, 2)])

/-- Fully split scalar CSR row 138965, above 376463. -/
theorem row_138965 : ordinaryPi (FullData.A.row (138965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 376463) := ⟨Elkies28.K28Q036.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138965 : Fin 149155) 376463
    Elkies28.K28Q036.datum169.translatedRoot Elkies28.K28Q036.datum170.translatedRoot Elkies28.K28Q036.datum171.translatedRoot
    Elkies28.K28Q036.datum169.exponent Elkies28.K28Q036.datum170.exponent Elkies28.K28Q036.datum171.exponent
    Elkies28.K28Q036.datum169.root Elkies28.K28Q036.datum170.root Elkies28.K28Q036.datum171.root
    31986 31987 31988
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum169 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum169 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum170 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum170 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum170 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum171 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum171 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum171 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31988, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138965) =
      [(31986, 2), (31987, 2), (31988, 2)])

/-- Fully split scalar CSR row 138966, above 376529. -/
theorem row_138966 : ordinaryPi (FullData.A.row (138966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 376529) := ⟨Elkies28.K28Q036.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138966 : Fin 149155) 376529
    Elkies28.K28Q036.datum177.translatedRoot Elkies28.K28Q036.datum178.translatedRoot Elkies28.K28Q036.datum179.translatedRoot
    Elkies28.K28Q036.datum177.exponent Elkies28.K28Q036.datum178.exponent Elkies28.K28Q036.datum179.exponent
    Elkies28.K28Q036.datum177.root Elkies28.K28Q036.datum178.root Elkies28.K28Q036.datum179.root
    31994 31995 31996
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum177 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum177 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum177 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum178 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum178 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum179 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum179 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31996, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138966) =
      [(31994, 2), (31995, 2), (31996, 2)])

/-- Fully split scalar CSR row 138967, above 376531. -/
theorem row_138967 : ordinaryPi (FullData.A.row (138967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 376531) := ⟨Elkies28.K28Q036.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138967 : Fin 149155) 376531
    Elkies28.K28Q036.datum180.translatedRoot Elkies28.K28Q036.datum181.translatedRoot Elkies28.K28Q036.datum182.translatedRoot
    Elkies28.K28Q036.datum180.exponent Elkies28.K28Q036.datum181.exponent Elkies28.K28Q036.datum182.exponent
    Elkies28.K28Q036.datum180.root Elkies28.K28Q036.datum181.root Elkies28.K28Q036.datum182.root
    31997 31998 31999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum180 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum180 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum181 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum181 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum182 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum182 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138967) =
      [(31997, 2), (31998, 2), (31999, 2)])

/-- Fully split scalar CSR row 138968, above 376603. -/
theorem row_138968 : ordinaryPi (FullData.A.row (138968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 376603) := ⟨Elkies28.K28Q036.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138968 : Fin 149155) 376603
    Elkies28.K28Q036.datum187.translatedRoot Elkies28.K28Q036.datum188.translatedRoot Elkies28.K28Q036.datum189.translatedRoot
    Elkies28.K28Q036.datum187.exponent Elkies28.K28Q036.datum188.exponent Elkies28.K28Q036.datum189.exponent
    Elkies28.K28Q036.datum187.root Elkies28.K28Q036.datum188.root Elkies28.K28Q036.datum189.root
    32004 32005 32006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum187 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum187 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum187 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum188 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum188 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum189 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum189 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138968) =
      [(32004, 2), (32005, 2), (32006, 2)])

/-- Fully split scalar CSR row 138969, above 376793. -/
theorem row_138969 : ordinaryPi (FullData.A.row (138969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 376793) := ⟨Elkies28.K28Q036.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138969 : Fin 149155) 376793
    Elkies28.K28Q036.datum198.translatedRoot Elkies28.K28Q036.datum199.translatedRoot Elkies28.K28Q036.datum200.translatedRoot
    Elkies28.K28Q036.datum198.exponent Elkies28.K28Q036.datum199.exponent Elkies28.K28Q036.datum200.exponent
    Elkies28.K28Q036.datum198.root Elkies28.K28Q036.datum199.root Elkies28.K28Q036.datum200.root
    32015 32016 32017
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum198 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum198 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum199 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum199 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum200 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum200 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32017, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138969) =
      [(32015, 2), (32016, 2), (32017, 2)])

/-- Fully split scalar CSR row 138970, above 376933. -/
theorem row_138970 : ordinaryPi (FullData.A.row (138970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 376933) := ⟨Elkies28.K28Q036.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138970 : Fin 149155) 376933
    Elkies28.K28Q036.datum210.translatedRoot Elkies28.K28Q036.datum211.translatedRoot Elkies28.K28Q036.datum212.translatedRoot
    Elkies28.K28Q036.datum210.exponent Elkies28.K28Q036.datum211.exponent Elkies28.K28Q036.datum212.exponent
    Elkies28.K28Q036.datum210.root Elkies28.K28Q036.datum211.root Elkies28.K28Q036.datum212.root
    32027 32028 32029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum210 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum210 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum211 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum211 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum212 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum212 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138970) =
      [(32027, 2), (32028, 2), (32029, 2)])

/-- Fully split scalar CSR row 138971, above 377051. -/
theorem row_138971 : ordinaryPi (FullData.A.row (138971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377051) := ⟨Elkies28.K28Q036.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138971 : Fin 149155) 377051
    Elkies28.K28Q036.datum215.translatedRoot Elkies28.K28Q036.datum216.translatedRoot Elkies28.K28Q036.datum217.translatedRoot
    Elkies28.K28Q036.datum215.exponent Elkies28.K28Q036.datum216.exponent Elkies28.K28Q036.datum217.exponent
    Elkies28.K28Q036.datum215.root Elkies28.K28Q036.datum216.root Elkies28.K28Q036.datum217.root
    32032 32033 32034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum215 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum215 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum216 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum216 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum217 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum217 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138971) =
      [(32032, 2), (32033, 2), (32034, 2)])

/-- Fully split scalar CSR row 138972, above 377219. -/
theorem row_138972 : ordinaryPi (FullData.A.row (138972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377219) := ⟨Elkies28.K28Q036.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138972 : Fin 149155) 377219
    Elkies28.K28Q036.datum221.translatedRoot Elkies28.K28Q036.datum222.translatedRoot Elkies28.K28Q036.datum223.translatedRoot
    Elkies28.K28Q036.datum221.exponent Elkies28.K28Q036.datum222.exponent Elkies28.K28Q036.datum223.exponent
    Elkies28.K28Q036.datum221.root Elkies28.K28Q036.datum222.root Elkies28.K28Q036.datum223.root
    32038 32039 32040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum221 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum221 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum222 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum222 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum223 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum223 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138972) =
      [(32038, 2), (32039, 2), (32040, 2)])

/-- Fully split scalar CSR row 138973, above 377327. -/
theorem row_138973 : ordinaryPi (FullData.A.row (138973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377327) := ⟨Elkies28.K28Q036.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138973 : Fin 149155) 377327
    Elkies28.K28Q036.datum229.translatedRoot Elkies28.K28Q036.datum230.translatedRoot Elkies28.K28Q036.datum231.translatedRoot
    Elkies28.K28Q036.datum229.exponent Elkies28.K28Q036.datum230.exponent Elkies28.K28Q036.datum231.exponent
    Elkies28.K28Q036.datum229.root Elkies28.K28Q036.datum230.root Elkies28.K28Q036.datum231.root
    32046 32047 32048
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum229 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum229 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum230 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum230 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum231 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum231 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum231 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32048, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138973) =
      [(32046, 2), (32047, 2), (32048, 2)])

/-- Fully split scalar CSR row 138974, above 377339. -/
theorem row_138974 : ordinaryPi (FullData.A.row (138974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377339) := ⟨Elkies28.K28Q036.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138974 : Fin 149155) 377339
    Elkies28.K28Q036.datum232.translatedRoot Elkies28.K28Q036.datum233.translatedRoot Elkies28.K28Q036.datum234.translatedRoot
    Elkies28.K28Q036.datum232.exponent Elkies28.K28Q036.datum233.exponent Elkies28.K28Q036.datum234.exponent
    Elkies28.K28Q036.datum232.root Elkies28.K28Q036.datum233.root Elkies28.K28Q036.datum234.root
    32049 32050 32051
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum232 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum232 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum233 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum233 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum234 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum234 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32051, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138974) =
      [(32049, 2), (32050, 2), (32051, 2)])

/-- Fully split scalar CSR row 138975, above 377353. -/
theorem row_138975 : ordinaryPi (FullData.A.row (138975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377353) := ⟨Elkies28.K28Q036.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138975 : Fin 149155) 377353
    Elkies28.K28Q036.datum236.translatedRoot Elkies28.K28Q036.datum237.translatedRoot Elkies28.K28Q036.datum238.translatedRoot
    Elkies28.K28Q036.datum236.exponent Elkies28.K28Q036.datum237.exponent Elkies28.K28Q036.datum238.exponent
    Elkies28.K28Q036.datum236.root Elkies28.K28Q036.datum237.root Elkies28.K28Q036.datum238.root
    32053 32054 32055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum236 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum236 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum237 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum237 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum238 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum238 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum238 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138975) =
      [(32053, 2), (32054, 2), (32055, 2)])

/-- Fully split scalar CSR row 138976, above 377387. -/
theorem row_138976 : ordinaryPi (FullData.A.row (138976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377387) := ⟨Elkies28.K28Q036.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138976 : Fin 149155) 377387
    Elkies28.K28Q036.datum240.translatedRoot Elkies28.K28Q036.datum241.translatedRoot Elkies28.K28Q036.datum242.translatedRoot
    Elkies28.K28Q036.datum240.exponent Elkies28.K28Q036.datum241.exponent Elkies28.K28Q036.datum242.exponent
    Elkies28.K28Q036.datum240.root Elkies28.K28Q036.datum241.root Elkies28.K28Q036.datum242.root
    32057 32058 32059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum240 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum240 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum241 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum241 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum242 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum242 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138976) =
      [(32057, 2), (32058, 2), (32059, 2)])

/-- Fully split scalar CSR row 138977, above 377681. -/
theorem row_138977 : ordinaryPi (FullData.A.row (138977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377681) := ⟨Elkies28.K28Q036.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138977 : Fin 149155) 377681
    Elkies28.K28Q036.datum252.translatedRoot Elkies28.K28Q036.datum253.translatedRoot Elkies28.K28Q036.datum254.translatedRoot
    Elkies28.K28Q036.datum252.exponent Elkies28.K28Q036.datum253.exponent Elkies28.K28Q036.datum254.exponent
    Elkies28.K28Q036.datum252.root Elkies28.K28Q036.datum253.root Elkies28.K28Q036.datum254.root
    32069 32070 32071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum252 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum252 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum253 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum253 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum254 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum254 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138977) =
      [(32069, 2), (32070, 2), (32071, 2)])

/-- Fully split scalar CSR row 138978, above 377717. -/
theorem row_138978 : ordinaryPi (FullData.A.row (138978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377717) := ⟨Elkies28.K28Q036.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138978 : Fin 149155) 377717
    Elkies28.K28Q036.datum256.translatedRoot Elkies28.K28Q036.datum257.translatedRoot Elkies28.K28Q036.datum258.translatedRoot
    Elkies28.K28Q036.datum256.exponent Elkies28.K28Q036.datum257.exponent Elkies28.K28Q036.datum258.exponent
    Elkies28.K28Q036.datum256.root Elkies28.K28Q036.datum257.root Elkies28.K28Q036.datum258.root
    32073 32074 32075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum256 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum256 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum257 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum257 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum258 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum258 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138978) =
      [(32073, 2), (32074, 2), (32075, 2)])

/-- Fully split scalar CSR row 138979, above 377749. -/
theorem row_138979 : ordinaryPi (FullData.A.row (138979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377749) := ⟨Elkies28.K28Q036.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138979 : Fin 149155) 377749
    Elkies28.K28Q036.datum259.translatedRoot Elkies28.K28Q036.datum260.translatedRoot Elkies28.K28Q036.datum261.translatedRoot
    Elkies28.K28Q036.datum259.exponent Elkies28.K28Q036.datum260.exponent Elkies28.K28Q036.datum261.exponent
    Elkies28.K28Q036.datum259.root Elkies28.K28Q036.datum260.root Elkies28.K28Q036.datum261.root
    32076 32077 32078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum259 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum259 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum260 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum260 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum261 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum261 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138979) =
      [(32076, 2), (32077, 2), (32078, 2)])

/-- Fully split scalar CSR row 138980, above 377873. -/
theorem row_138980 : ordinaryPi (FullData.A.row (138980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377873) := ⟨Elkies28.K28Q036.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138980 : Fin 149155) 377873
    Elkies28.K28Q036.datum266.translatedRoot Elkies28.K28Q036.datum267.translatedRoot Elkies28.K28Q036.datum268.translatedRoot
    Elkies28.K28Q036.datum266.exponent Elkies28.K28Q036.datum267.exponent Elkies28.K28Q036.datum268.exponent
    Elkies28.K28Q036.datum266.root Elkies28.K28Q036.datum267.root Elkies28.K28Q036.datum268.root
    32083 32084 32085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum266 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum266 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum267 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum267 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum268 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum268 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138980) =
      [(32083, 2), (32084, 2), (32085, 2)])

/-- Fully split scalar CSR row 138981, above 377887. -/
theorem row_138981 : ordinaryPi (FullData.A.row (138981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377887) := ⟨Elkies28.K28Q036.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138981 : Fin 149155) 377887
    Elkies28.K28Q036.datum269.translatedRoot Elkies28.K28Q036.datum270.translatedRoot Elkies28.K28Q036.datum271.translatedRoot
    Elkies28.K28Q036.datum269.exponent Elkies28.K28Q036.datum270.exponent Elkies28.K28Q036.datum271.exponent
    Elkies28.K28Q036.datum269.root Elkies28.K28Q036.datum270.root Elkies28.K28Q036.datum271.root
    32086 32087 32088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum269 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum269 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum270 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum270 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum271 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum271 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138981) =
      [(32086, 2), (32087, 2), (32088, 2)])

/-- Fully split scalar CSR row 138982, above 377911. -/
theorem row_138982 : ordinaryPi (FullData.A.row (138982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 377911) := ⟨Elkies28.K28Q036.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138982 : Fin 149155) 377911
    Elkies28.K28Q036.datum272.translatedRoot Elkies28.K28Q036.datum273.translatedRoot Elkies28.K28Q036.datum274.translatedRoot
    Elkies28.K28Q036.datum272.exponent Elkies28.K28Q036.datum273.exponent Elkies28.K28Q036.datum274.exponent
    Elkies28.K28Q036.datum272.root Elkies28.K28Q036.datum273.root Elkies28.K28Q036.datum274.root
    32089 32090 32091
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum272 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum272 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum273 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum273 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum274 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum274 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32091, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138982) =
      [(32089, 2), (32090, 2), (32091, 2)])

/-- Fully split scalar CSR row 138983, above 378083. -/
theorem row_138983 : ordinaryPi (FullData.A.row (138983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378083) := ⟨Elkies28.K28Q036.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138983 : Fin 149155) 378083
    Elkies28.K28Q036.datum281.translatedRoot Elkies28.K28Q036.datum282.translatedRoot Elkies28.K28Q036.datum283.translatedRoot
    Elkies28.K28Q036.datum281.exponent Elkies28.K28Q036.datum282.exponent Elkies28.K28Q036.datum283.exponent
    Elkies28.K28Q036.datum281.root Elkies28.K28Q036.datum282.root Elkies28.K28Q036.datum283.root
    32098 32099 32100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum281 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum281 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum282 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum282 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum283 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum283 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138983) =
      [(32098, 2), (32099, 2), (32100, 2)])

/-- Fully split scalar CSR row 138984, above 378101. -/
theorem row_138984 : ordinaryPi (FullData.A.row (138984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378101) := ⟨Elkies28.K28Q036.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138984 : Fin 149155) 378101
    Elkies28.K28Q036.datum284.translatedRoot Elkies28.K28Q036.datum285.translatedRoot Elkies28.K28Q036.datum286.translatedRoot
    Elkies28.K28Q036.datum284.exponent Elkies28.K28Q036.datum285.exponent Elkies28.K28Q036.datum286.exponent
    Elkies28.K28Q036.datum284.root Elkies28.K28Q036.datum285.root Elkies28.K28Q036.datum286.root
    32101 32102 32103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum284 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum284 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum285 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum285 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum286 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum286 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138984) =
      [(32101, 2), (32102, 2), (32103, 2)])

/-- Fully split scalar CSR row 138985, above 378127. -/
theorem row_138985 : ordinaryPi (FullData.A.row (138985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378127) := ⟨Elkies28.K28Q036.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138985 : Fin 149155) 378127
    Elkies28.K28Q036.datum287.translatedRoot Elkies28.K28Q036.datum288.translatedRoot Elkies28.K28Q036.datum289.translatedRoot
    Elkies28.K28Q036.datum287.exponent Elkies28.K28Q036.datum288.exponent Elkies28.K28Q036.datum289.exponent
    Elkies28.K28Q036.datum287.root Elkies28.K28Q036.datum288.root Elkies28.K28Q036.datum289.root
    32104 32105 32106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum287 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum287 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum287 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum288 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum288 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum289 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum289 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum289 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138985) =
      [(32104, 2), (32105, 2), (32106, 2)])

/-- Fully split scalar CSR row 138986, above 378229. -/
theorem row_138986 : ordinaryPi (FullData.A.row (138986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378229) := ⟨Elkies28.K28Q036.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138986 : Fin 149155) 378229
    Elkies28.K28Q036.datum294.translatedRoot Elkies28.K28Q036.datum295.translatedRoot Elkies28.K28Q036.datum296.translatedRoot
    Elkies28.K28Q036.datum294.exponent Elkies28.K28Q036.datum295.exponent Elkies28.K28Q036.datum296.exponent
    Elkies28.K28Q036.datum294.root Elkies28.K28Q036.datum295.root Elkies28.K28Q036.datum296.root
    32111 32112 32113
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum294 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum294 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum295 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum295 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum296 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum296 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum296 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32113, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138986) =
      [(32111, 2), (32112, 2), (32113, 2)])

/-- Fully split scalar CSR row 138987, above 378289. -/
theorem row_138987 : ordinaryPi (FullData.A.row (138987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378289) := ⟨Elkies28.K28Q036.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138987 : Fin 149155) 378289
    Elkies28.K28Q036.datum301.translatedRoot Elkies28.K28Q036.datum302.translatedRoot Elkies28.K28Q036.datum303.translatedRoot
    Elkies28.K28Q036.datum301.exponent Elkies28.K28Q036.datum302.exponent Elkies28.K28Q036.datum303.exponent
    Elkies28.K28Q036.datum301.root Elkies28.K28Q036.datum302.root Elkies28.K28Q036.datum303.root
    32118 32119 32120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum301 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum301 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum302 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum302 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum302 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum303 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum303 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138987) =
      [(32118, 2), (32119, 2), (32120, 2)])

/-- Fully split scalar CSR row 138988, above 378407. -/
theorem row_138988 : ordinaryPi (FullData.A.row (138988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378407) := ⟨Elkies28.K28Q036.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138988 : Fin 149155) 378407
    Elkies28.K28Q036.datum306.translatedRoot Elkies28.K28Q036.datum307.translatedRoot Elkies28.K28Q036.datum308.translatedRoot
    Elkies28.K28Q036.datum306.exponent Elkies28.K28Q036.datum307.exponent Elkies28.K28Q036.datum308.exponent
    Elkies28.K28Q036.datum306.root Elkies28.K28Q036.datum307.root Elkies28.K28Q036.datum308.root
    32123 32124 32125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum306 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum306 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum307 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum307 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum307 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum308 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum308 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138988) =
      [(32123, 2), (32124, 2), (32125, 2)])

/-- Fully split scalar CSR row 138989, above 378509. -/
theorem row_138989 : ordinaryPi (FullData.A.row (138989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378509) := ⟨Elkies28.K28Q036.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138989 : Fin 149155) 378509
    Elkies28.K28Q036.datum312.translatedRoot Elkies28.K28Q036.datum313.translatedRoot Elkies28.K28Q036.datum314.translatedRoot
    Elkies28.K28Q036.datum312.exponent Elkies28.K28Q036.datum313.exponent Elkies28.K28Q036.datum314.exponent
    Elkies28.K28Q036.datum312.root Elkies28.K28Q036.datum313.root Elkies28.K28Q036.datum314.root
    32129 32130 32131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum312 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum312 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum312 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum313 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum313 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum314 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum314 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138989) =
      [(32129, 2), (32130, 2), (32131, 2)])

/-- Fully split scalar CSR row 138990, above 378629. -/
theorem row_138990 : ordinaryPi (FullData.A.row (138990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378629) := ⟨Elkies28.K28Q036.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138990 : Fin 149155) 378629
    Elkies28.K28Q036.datum320.translatedRoot Elkies28.K28Q036.datum321.translatedRoot Elkies28.K28Q036.datum322.translatedRoot
    Elkies28.K28Q036.datum320.exponent Elkies28.K28Q036.datum321.exponent Elkies28.K28Q036.datum322.exponent
    Elkies28.K28Q036.datum320.root Elkies28.K28Q036.datum321.root Elkies28.K28Q036.datum322.root
    32137 32138 32139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum320 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum320 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum321 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum321 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum322 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum322 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138990) =
      [(32137, 2), (32138, 2), (32139, 2)])

/-- Fully split scalar CSR row 138991, above 378713. -/
theorem row_138991 : ordinaryPi (FullData.A.row (138991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378713) := ⟨Elkies28.K28Q036.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138991 : Fin 149155) 378713
    Elkies28.K28Q036.datum325.translatedRoot Elkies28.K28Q036.datum326.translatedRoot Elkies28.K28Q036.datum327.translatedRoot
    Elkies28.K28Q036.datum325.exponent Elkies28.K28Q036.datum326.exponent Elkies28.K28Q036.datum327.exponent
    Elkies28.K28Q036.datum325.root Elkies28.K28Q036.datum326.root Elkies28.K28Q036.datum327.root
    32142 32143 32144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum325 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum325 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum326 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum326 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum327 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum327 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138991) =
      [(32142, 2), (32143, 2), (32144, 2)])

/-- Fully split scalar CSR row 138992, above 378757. -/
theorem row_138992 : ordinaryPi (FullData.A.row (138992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378757) := ⟨Elkies28.K28Q036.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138992 : Fin 149155) 378757
    Elkies28.K28Q036.datum328.translatedRoot Elkies28.K28Q036.datum329.translatedRoot Elkies28.K28Q036.datum330.translatedRoot
    Elkies28.K28Q036.datum328.exponent Elkies28.K28Q036.datum329.exponent Elkies28.K28Q036.datum330.exponent
    Elkies28.K28Q036.datum328.root Elkies28.K28Q036.datum329.root Elkies28.K28Q036.datum330.root
    32145 32146 32147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum328 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum328 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum329 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum329 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum330 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum330 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138992) =
      [(32145, 2), (32146, 2), (32147, 2)])

/-- Fully split scalar CSR row 138993, above 378761. -/
theorem row_138993 : ordinaryPi (FullData.A.row (138993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378761) := ⟨Elkies28.K28Q036.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138993 : Fin 149155) 378761
    Elkies28.K28Q036.datum331.translatedRoot Elkies28.K28Q036.datum332.translatedRoot Elkies28.K28Q036.datum333.translatedRoot
    Elkies28.K28Q036.datum331.exponent Elkies28.K28Q036.datum332.exponent Elkies28.K28Q036.datum333.exponent
    Elkies28.K28Q036.datum331.root Elkies28.K28Q036.datum332.root Elkies28.K28Q036.datum333.root
    32148 32149 32150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum331 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum331 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum332 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum332 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum333 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum333 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138993) =
      [(32148, 2), (32149, 2), (32150, 2)])

/-- Fully split scalar CSR row 138994, above 378793. -/
theorem row_138994 : ordinaryPi (FullData.A.row (138994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378793) := ⟨Elkies28.K28Q036.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138994 : Fin 149155) 378793
    Elkies28.K28Q036.datum334.translatedRoot Elkies28.K28Q036.datum335.translatedRoot Elkies28.K28Q036.datum336.translatedRoot
    Elkies28.K28Q036.datum334.exponent Elkies28.K28Q036.datum335.exponent Elkies28.K28Q036.datum336.exponent
    Elkies28.K28Q036.datum334.root Elkies28.K28Q036.datum335.root Elkies28.K28Q036.datum336.root
    32151 32152 32153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum334 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum334 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum335 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum335 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum336 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum336 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138994) =
      [(32151, 2), (32152, 2), (32153, 2)])

/-- Fully split scalar CSR row 138995, above 378977. -/
theorem row_138995 : ordinaryPi (FullData.A.row (138995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378977) := ⟨Elkies28.K28Q036.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138995 : Fin 149155) 378977
    Elkies28.K28Q036.datum343.translatedRoot Elkies28.K28Q036.datum344.translatedRoot Elkies28.K28Q036.datum345.translatedRoot
    Elkies28.K28Q036.datum343.exponent Elkies28.K28Q036.datum344.exponent Elkies28.K28Q036.datum345.exponent
    Elkies28.K28Q036.datum343.root Elkies28.K28Q036.datum344.root Elkies28.K28Q036.datum345.root
    32160 32161 32162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum343 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum343 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum344 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum344 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum345 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum345 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138995) =
      [(32160, 2), (32161, 2), (32162, 2)])

/-- Fully split scalar CSR row 138996, above 378997. -/
theorem row_138996 : ordinaryPi (FullData.A.row (138996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 378997) := ⟨Elkies28.K28Q036.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138996 : Fin 149155) 378997
    Elkies28.K28Q036.datum346.translatedRoot Elkies28.K28Q036.datum347.translatedRoot Elkies28.K28Q036.datum348.translatedRoot
    Elkies28.K28Q036.datum346.exponent Elkies28.K28Q036.datum347.exponent Elkies28.K28Q036.datum348.exponent
    Elkies28.K28Q036.datum346.root Elkies28.K28Q036.datum347.root Elkies28.K28Q036.datum348.root
    32163 32164 32165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum346 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum346 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum347 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum347 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum348 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum348 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138996) =
      [(32163, 2), (32164, 2), (32165, 2)])

/-- Fully split scalar CSR row 138997, above 379033. -/
theorem row_138997 : ordinaryPi (FullData.A.row (138997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379033) := ⟨Elkies28.K28Q036.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138997 : Fin 149155) 379033
    Elkies28.K28Q036.datum352.translatedRoot Elkies28.K28Q036.datum353.translatedRoot Elkies28.K28Q036.datum354.translatedRoot
    Elkies28.K28Q036.datum352.exponent Elkies28.K28Q036.datum353.exponent Elkies28.K28Q036.datum354.exponent
    Elkies28.K28Q036.datum352.root Elkies28.K28Q036.datum353.root Elkies28.K28Q036.datum354.root
    32169 32170 32171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum352 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum352 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum353 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum353 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum353 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum354 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum354 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138997) =
      [(32169, 2), (32170, 2), (32171, 2)])

/-- Fully split scalar CSR row 138998, above 379073. -/
theorem row_138998 : ordinaryPi (FullData.A.row (138998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379073) := ⟨Elkies28.K28Q036.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138998 : Fin 149155) 379073
    Elkies28.K28Q036.datum356.translatedRoot Elkies28.K28Q036.datum357.translatedRoot Elkies28.K28Q036.datum358.translatedRoot
    Elkies28.K28Q036.datum356.exponent Elkies28.K28Q036.datum357.exponent Elkies28.K28Q036.datum358.exponent
    Elkies28.K28Q036.datum356.root Elkies28.K28Q036.datum357.root Elkies28.K28Q036.datum358.root
    32173 32174 32175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum356 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum356 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum357 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum357 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum358 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum358 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138998) =
      [(32173, 2), (32174, 2), (32175, 2)])

/-- Fully split scalar CSR row 138999, above 379123. -/
theorem row_138999 : ordinaryPi (FullData.A.row (138999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379123) := ⟨Elkies28.K28Q036.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138999 : Fin 149155) 379123
    Elkies28.K28Q036.datum362.translatedRoot Elkies28.K28Q036.datum363.translatedRoot Elkies28.K28Q036.datum364.translatedRoot
    Elkies28.K28Q036.datum362.exponent Elkies28.K28Q036.datum363.exponent Elkies28.K28Q036.datum364.exponent
    Elkies28.K28Q036.datum362.root Elkies28.K28Q036.datum363.root Elkies28.K28Q036.datum364.root
    32179 32180 32181
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum362 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum362 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum363 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum363 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum364 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum364 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32181, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138999) =
      [(32179, 2), (32180, 2), (32181, 2)])

/-- Fully split scalar CSR row 139000, above 379147. -/
theorem row_139000 : ordinaryPi (FullData.A.row (139000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379147) := ⟨Elkies28.K28Q036.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139000 : Fin 149155) 379147
    Elkies28.K28Q036.datum365.translatedRoot Elkies28.K28Q036.datum366.translatedRoot Elkies28.K28Q036.datum367.translatedRoot
    Elkies28.K28Q036.datum365.exponent Elkies28.K28Q036.datum366.exponent Elkies28.K28Q036.datum367.exponent
    Elkies28.K28Q036.datum365.root Elkies28.K28Q036.datum366.root Elkies28.K28Q036.datum367.root
    32182 32183 32184
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum365 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum365 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum366 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum366 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum367 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum367 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32184, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139000) =
      [(32182, 2), (32183, 2), (32184, 2)])

/-- Fully split scalar CSR row 139001, above 379207. -/
theorem row_139001 : ordinaryPi (FullData.A.row (139001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379207) := ⟨Elkies28.K28Q036.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139001 : Fin 149155) 379207
    Elkies28.K28Q036.datum372.translatedRoot Elkies28.K28Q036.datum373.translatedRoot Elkies28.K28Q036.datum374.translatedRoot
    Elkies28.K28Q036.datum372.exponent Elkies28.K28Q036.datum373.exponent Elkies28.K28Q036.datum374.exponent
    Elkies28.K28Q036.datum372.root Elkies28.K28Q036.datum373.root Elkies28.K28Q036.datum374.root
    32189 32190 32191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum372 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum372 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum373 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum373 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum374 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum374 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139001) =
      [(32189, 2), (32190, 2), (32191, 2)])

/-- Fully split scalar CSR row 139002, above 379343. -/
theorem row_139002 : ordinaryPi (FullData.A.row (139002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379343) := ⟨Elkies28.K28Q036.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139002 : Fin 149155) 379343
    Elkies28.K28Q036.datum376.translatedRoot Elkies28.K28Q036.datum377.translatedRoot Elkies28.K28Q036.datum378.translatedRoot
    Elkies28.K28Q036.datum376.exponent Elkies28.K28Q036.datum377.exponent Elkies28.K28Q036.datum378.exponent
    Elkies28.K28Q036.datum376.root Elkies28.K28Q036.datum377.root Elkies28.K28Q036.datum378.root
    32193 32194 32195
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum376 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum376 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum377 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum377 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum378 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum378 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32195, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139002) =
      [(32193, 2), (32194, 2), (32195, 2)])

/-- Fully split scalar CSR row 139003, above 379441. -/
theorem row_139003 : ordinaryPi (FullData.A.row (139003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379441) := ⟨Elkies28.K28Q036.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139003 : Fin 149155) 379441
    Elkies28.K28Q036.datum382.translatedRoot Elkies28.K28Q036.datum383.translatedRoot Elkies28.K28Q036.datum384.translatedRoot
    Elkies28.K28Q036.datum382.exponent Elkies28.K28Q036.datum383.exponent Elkies28.K28Q036.datum384.exponent
    Elkies28.K28Q036.datum382.root Elkies28.K28Q036.datum383.root Elkies28.K28Q036.datum384.root
    32199 32200 32201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum382 ∈ Elkies28.K28C160.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum382 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum383 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum383 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum384 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum384 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139003) =
      [(32199, 2), (32200, 2), (32201, 2)])

/-- Fully split scalar CSR row 139004, above 379459. -/
theorem row_139004 : ordinaryPi (FullData.A.row (139004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379459) := ⟨Elkies28.K28Q036.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139004 : Fin 149155) 379459
    Elkies28.K28Q036.datum385.translatedRoot Elkies28.K28Q036.datum386.translatedRoot Elkies28.K28Q036.datum387.translatedRoot
    Elkies28.K28Q036.datum385.exponent Elkies28.K28Q036.datum386.exponent Elkies28.K28Q036.datum387.exponent
    Elkies28.K28Q036.datum385.root Elkies28.K28Q036.datum386.root Elkies28.K28Q036.datum387.root
    32202 32203 32204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum385 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum385 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum386 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum386 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum387 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum387 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139004) =
      [(32202, 2), (32203, 2), (32204, 2)])

/-- Fully split scalar CSR row 139005, above 379513. -/
theorem row_139005 : ordinaryPi (FullData.A.row (139005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379513) := ⟨Elkies28.K28Q036.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139005 : Fin 149155) 379513
    Elkies28.K28Q036.datum388.translatedRoot Elkies28.K28Q036.datum389.translatedRoot Elkies28.K28Q036.datum390.translatedRoot
    Elkies28.K28Q036.datum388.exponent Elkies28.K28Q036.datum389.exponent Elkies28.K28Q036.datum390.exponent
    Elkies28.K28Q036.datum388.root Elkies28.K28Q036.datum389.root Elkies28.K28Q036.datum390.root
    32205 32206 32207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum388 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum388 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum389 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum389 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum390 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum390 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139005) =
      [(32205, 2), (32206, 2), (32207, 2)])

/-- Fully split scalar CSR row 139006, above 379597. -/
theorem row_139006 : ordinaryPi (FullData.A.row (139006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379597) := ⟨Elkies28.K28Q036.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139006 : Fin 149155) 379597
    Elkies28.K28Q036.datum394.translatedRoot Elkies28.K28Q036.datum395.translatedRoot Elkies28.K28Q036.datum396.translatedRoot
    Elkies28.K28Q036.datum394.exponent Elkies28.K28Q036.datum395.exponent Elkies28.K28Q036.datum396.exponent
    Elkies28.K28Q036.datum394.root Elkies28.K28Q036.datum395.root Elkies28.K28Q036.datum396.root
    32211 32212 32213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum394 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum394 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum395 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum395 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum396 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum396 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139006) =
      [(32211, 2), (32212, 2), (32213, 2)])

/-- Fully split scalar CSR row 139007, above 379663. -/
theorem row_139007 : ordinaryPi (FullData.A.row (139007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379663) := ⟨Elkies28.K28Q037.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139007 : Fin 149155) 379663
    Elkies28.K28Q037.datum000.translatedRoot Elkies28.K28Q037.datum001.translatedRoot Elkies28.K28Q037.datum002.translatedRoot
    Elkies28.K28Q037.datum000.exponent Elkies28.K28Q037.datum001.exponent Elkies28.K28Q037.datum002.exponent
    Elkies28.K28Q037.datum000.root Elkies28.K28Q037.datum001.root Elkies28.K28Q037.datum002.root
    32217 32218 32219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum000 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum000 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum001 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum001 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum002 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum002 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139007) =
      [(32217, 2), (32218, 2), (32219, 2)])

/-- Fully split scalar CSR row 139008, above 379777. -/
theorem row_139008 : ordinaryPi (FullData.A.row (139008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379777) := ⟨Elkies28.K28Q037.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139008 : Fin 149155) 379777
    Elkies28.K28Q037.datum011.translatedRoot Elkies28.K28Q037.datum012.translatedRoot Elkies28.K28Q037.datum013.translatedRoot
    Elkies28.K28Q037.datum011.exponent Elkies28.K28Q037.datum012.exponent Elkies28.K28Q037.datum013.exponent
    Elkies28.K28Q037.datum011.root Elkies28.K28Q037.datum012.root Elkies28.K28Q037.datum013.root
    32228 32229 32230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum011 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum011 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum012 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum012 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum013 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum013 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139008) =
      [(32228, 2), (32229, 2), (32230, 2)])

/-- Fully split scalar CSR row 139009, above 379903. -/
theorem row_139009 : ordinaryPi (FullData.A.row (139009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379903) := ⟨Elkies28.K28Q037.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139009 : Fin 149155) 379903
    Elkies28.K28Q037.datum020.translatedRoot Elkies28.K28Q037.datum021.translatedRoot Elkies28.K28Q037.datum022.translatedRoot
    Elkies28.K28Q037.datum020.exponent Elkies28.K28Q037.datum021.exponent Elkies28.K28Q037.datum022.exponent
    Elkies28.K28Q037.datum020.root Elkies28.K28Q037.datum021.root Elkies28.K28Q037.datum022.root
    32237 32238 32239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum020 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum020 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum021 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum021 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum022 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum022 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139009) =
      [(32237, 2), (32238, 2), (32239, 2)])

/-- Fully split scalar CSR row 139010, above 379909. -/
theorem row_139010 : ordinaryPi (FullData.A.row (139010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379909) := ⟨Elkies28.K28Q037.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139010 : Fin 149155) 379909
    Elkies28.K28Q037.datum023.translatedRoot Elkies28.K28Q037.datum024.translatedRoot Elkies28.K28Q037.datum025.translatedRoot
    Elkies28.K28Q037.datum023.exponent Elkies28.K28Q037.datum024.exponent Elkies28.K28Q037.datum025.exponent
    Elkies28.K28Q037.datum023.root Elkies28.K28Q037.datum024.root Elkies28.K28Q037.datum025.root
    32240 32241 32242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum023 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum023 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum024 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum024 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum025 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum025 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139010) =
      [(32240, 2), (32241, 2), (32242, 2)])

/-- Fully split scalar CSR row 139011, above 379927. -/
theorem row_139011 : ordinaryPi (FullData.A.row (139011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 379927) := ⟨Elkies28.K28Q037.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139011 : Fin 149155) 379927
    Elkies28.K28Q037.datum026.translatedRoot Elkies28.K28Q037.datum027.translatedRoot Elkies28.K28Q037.datum028.translatedRoot
    Elkies28.K28Q037.datum026.exponent Elkies28.K28Q037.datum027.exponent Elkies28.K28Q037.datum028.exponent
    Elkies28.K28Q037.datum026.root Elkies28.K28Q037.datum027.root Elkies28.K28Q037.datum028.root
    32243 32244 32245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum026 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum026 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum027 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum027 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum027 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum028 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum028 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum028 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139011) =
      [(32243, 2), (32244, 2), (32245, 2)])

/-- Fully split scalar CSR row 139012, above 380231. -/
theorem row_139012 : ordinaryPi (FullData.A.row (139012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 380231) := ⟨Elkies28.K28Q037.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139012 : Fin 149155) 380231
    Elkies28.K28Q037.datum041.translatedRoot Elkies28.K28Q037.datum042.translatedRoot Elkies28.K28Q037.datum043.translatedRoot
    Elkies28.K28Q037.datum041.exponent Elkies28.K28Q037.datum042.exponent Elkies28.K28Q037.datum043.exponent
    Elkies28.K28Q037.datum041.root Elkies28.K28Q037.datum042.root Elkies28.K28Q037.datum043.root
    32258 32259 32260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum041 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum041 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum041 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum042 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum042 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum043 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum043 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139012) =
      [(32258, 2), (32259, 2), (32260, 2)])

/-- Fully split scalar CSR row 139013, above 380291. -/
theorem row_139013 : ordinaryPi (FullData.A.row (139013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 380291) := ⟨Elkies28.K28Q037.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139013 : Fin 149155) 380291
    Elkies28.K28Q037.datum047.translatedRoot Elkies28.K28Q037.datum048.translatedRoot Elkies28.K28Q037.datum049.translatedRoot
    Elkies28.K28Q037.datum047.exponent Elkies28.K28Q037.datum048.exponent Elkies28.K28Q037.datum049.exponent
    Elkies28.K28Q037.datum047.root Elkies28.K28Q037.datum048.root Elkies28.K28Q037.datum049.root
    32264 32265 32266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum047 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum047 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum048 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum048 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum049 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum049 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum049 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139013) =
      [(32264, 2), (32265, 2), (32266, 2)])

/-- Fully split scalar CSR row 139014, above 380447. -/
theorem row_139014 : ordinaryPi (FullData.A.row (139014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 380447) := ⟨Elkies28.K28Q037.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139014 : Fin 149155) 380447
    Elkies28.K28Q037.datum054.translatedRoot Elkies28.K28Q037.datum055.translatedRoot Elkies28.K28Q037.datum056.translatedRoot
    Elkies28.K28Q037.datum054.exponent Elkies28.K28Q037.datum055.exponent Elkies28.K28Q037.datum056.exponent
    Elkies28.K28Q037.datum054.root Elkies28.K28Q037.datum055.root Elkies28.K28Q037.datum056.root
    32271 32272 32273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum054 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum054 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum055 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum055 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum056 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum056 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139014) =
      [(32271, 2), (32272, 2), (32273, 2)])

/-- Fully split scalar CSR row 139015, above 380503. -/
theorem row_139015 : ordinaryPi (FullData.A.row (139015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 380503) := ⟨Elkies28.K28Q037.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139015 : Fin 149155) 380503
    Elkies28.K28Q037.datum059.translatedRoot Elkies28.K28Q037.datum060.translatedRoot Elkies28.K28Q037.datum061.translatedRoot
    Elkies28.K28Q037.datum059.exponent Elkies28.K28Q037.datum060.exponent Elkies28.K28Q037.datum061.exponent
    Elkies28.K28Q037.datum059.root Elkies28.K28Q037.datum060.root Elkies28.K28Q037.datum061.root
    32276 32277 32278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum059 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum059 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum060 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum060 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum061 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum061 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139015) =
      [(32276, 2), (32277, 2), (32278, 2)])

/-- Fully split scalar CSR row 139016, above 380621. -/
theorem row_139016 : ordinaryPi (FullData.A.row (139016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 380621) := ⟨Elkies28.K28Q037.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139016 : Fin 149155) 380621
    Elkies28.K28Q037.datum064.translatedRoot Elkies28.K28Q037.datum065.translatedRoot Elkies28.K28Q037.datum066.translatedRoot
    Elkies28.K28Q037.datum064.exponent Elkies28.K28Q037.datum065.exponent Elkies28.K28Q037.datum066.exponent
    Elkies28.K28Q037.datum064.root Elkies28.K28Q037.datum065.root Elkies28.K28Q037.datum066.root
    32281 32282 32283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum064 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum064 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum065 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum065 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum066 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum066 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139016) =
      [(32281, 2), (32282, 2), (32283, 2)])

/-- Fully split scalar CSR row 139017, above 380651. -/
theorem row_139017 : ordinaryPi (FullData.A.row (139017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 380651) := ⟨Elkies28.K28Q037.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139017 : Fin 149155) 380651
    Elkies28.K28Q037.datum070.translatedRoot Elkies28.K28Q037.datum071.translatedRoot Elkies28.K28Q037.datum072.translatedRoot
    Elkies28.K28Q037.datum070.exponent Elkies28.K28Q037.datum071.exponent Elkies28.K28Q037.datum072.exponent
    Elkies28.K28Q037.datum070.root Elkies28.K28Q037.datum071.root Elkies28.K28Q037.datum072.root
    32287 32288 32289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum070 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum070 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum071 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum071 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum072 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum072 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139017) =
      [(32287, 2), (32288, 2), (32289, 2)])

/-- Fully split scalar CSR row 139018, above 380729. -/
theorem row_139018 : ordinaryPi (FullData.A.row (139018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 380729) := ⟨Elkies28.K28Q037.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139018 : Fin 149155) 380729
    Elkies28.K28Q037.datum075.translatedRoot Elkies28.K28Q037.datum076.translatedRoot Elkies28.K28Q037.datum077.translatedRoot
    Elkies28.K28Q037.datum075.exponent Elkies28.K28Q037.datum076.exponent Elkies28.K28Q037.datum077.exponent
    Elkies28.K28Q037.datum075.root Elkies28.K28Q037.datum076.root Elkies28.K28Q037.datum077.root
    32292 32293 32294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum075 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum075 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum076 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum076 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum077 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum077 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139018) =
      [(32292, 2), (32293, 2), (32294, 2)])

/-- Fully split scalar CSR row 139019, above 380797. -/
theorem row_139019 : ordinaryPi (FullData.A.row (139019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 380797) := ⟨Elkies28.K28Q037.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139019 : Fin 149155) 380797
    Elkies28.K28Q037.datum079.translatedRoot Elkies28.K28Q037.datum080.translatedRoot Elkies28.K28Q037.datum081.translatedRoot
    Elkies28.K28Q037.datum079.exponent Elkies28.K28Q037.datum080.exponent Elkies28.K28Q037.datum081.exponent
    Elkies28.K28Q037.datum079.root Elkies28.K28Q037.datum080.root Elkies28.K28Q037.datum081.root
    32296 32297 32298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum079 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum079 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum080 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum080 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum081 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum081 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139019) =
      [(32296, 2), (32297, 2), (32298, 2)])

/-- Fully split scalar CSR row 139020, above 380839. -/
theorem row_139020 : ordinaryPi (FullData.A.row (139020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 380839) := ⟨Elkies28.K28Q037.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139020 : Fin 149155) 380839
    Elkies28.K28Q037.datum084.translatedRoot Elkies28.K28Q037.datum085.translatedRoot Elkies28.K28Q037.datum086.translatedRoot
    Elkies28.K28Q037.datum084.exponent Elkies28.K28Q037.datum085.exponent Elkies28.K28Q037.datum086.exponent
    Elkies28.K28Q037.datum084.root Elkies28.K28Q037.datum085.root Elkies28.K28Q037.datum086.root
    32301 32302 32303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum084 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum084 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum085 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum085 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum086 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum086 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139020) =
      [(32301, 2), (32302, 2), (32303, 2)])

/-- Fully split scalar CSR row 139021, above 380867. -/
theorem row_139021 : ordinaryPi (FullData.A.row (139021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 380867) := ⟨Elkies28.K28Q037.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139021 : Fin 149155) 380867
    Elkies28.K28Q037.datum088.translatedRoot Elkies28.K28Q037.datum089.translatedRoot Elkies28.K28Q037.datum090.translatedRoot
    Elkies28.K28Q037.datum088.exponent Elkies28.K28Q037.datum089.exponent Elkies28.K28Q037.datum090.exponent
    Elkies28.K28Q037.datum088.root Elkies28.K28Q037.datum089.root Elkies28.K28Q037.datum090.root
    32305 32306 32307
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum088 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum088 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum089 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum089 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum090 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum090 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32307, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139021) =
      [(32305, 2), (32306, 2), (32307, 2)])

/-- Fully split scalar CSR row 139022, above 380909. -/
theorem row_139022 : ordinaryPi (FullData.A.row (139022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 380909) := ⟨Elkies28.K28Q037.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139022 : Fin 149155) 380909
    Elkies28.K28Q037.datum093.translatedRoot Elkies28.K28Q037.datum094.translatedRoot Elkies28.K28Q037.datum095.translatedRoot
    Elkies28.K28Q037.datum093.exponent Elkies28.K28Q037.datum094.exponent Elkies28.K28Q037.datum095.exponent
    Elkies28.K28Q037.datum093.root Elkies28.K28Q037.datum094.root Elkies28.K28Q037.datum095.root
    32310 32311 32312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum093 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum093 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum094 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum094 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum095 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum095 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139022) =
      [(32310, 2), (32311, 2), (32312, 2)])

/-- Fully split scalar CSR row 139023, above 381001. -/
theorem row_139023 : ordinaryPi (FullData.A.row (139023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381001) := ⟨Elkies28.K28Q037.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139023 : Fin 149155) 381001
    Elkies28.K28Q037.datum102.translatedRoot Elkies28.K28Q037.datum103.translatedRoot Elkies28.K28Q037.datum104.translatedRoot
    Elkies28.K28Q037.datum102.exponent Elkies28.K28Q037.datum103.exponent Elkies28.K28Q037.datum104.exponent
    Elkies28.K28Q037.datum102.root Elkies28.K28Q037.datum103.root Elkies28.K28Q037.datum104.root
    32319 32320 32321
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum102 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum102 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum103 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum103 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum104 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum104 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32321, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139023) =
      [(32319, 2), (32320, 2), (32321, 2)])

/-- Fully split scalar CSR row 139024, above 381233. -/
theorem row_139024 : ordinaryPi (FullData.A.row (139024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381233) := ⟨Elkies28.K28Q037.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139024 : Fin 149155) 381233
    Elkies28.K28Q037.datum112.translatedRoot Elkies28.K28Q037.datum113.translatedRoot Elkies28.K28Q037.datum114.translatedRoot
    Elkies28.K28Q037.datum112.exponent Elkies28.K28Q037.datum113.exponent Elkies28.K28Q037.datum114.exponent
    Elkies28.K28Q037.datum112.root Elkies28.K28Q037.datum113.root Elkies28.K28Q037.datum114.root
    32329 32330 32331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum112 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum112 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum113 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum113 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum114 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum114 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139024) =
      [(32329, 2), (32330, 2), (32331, 2)])

/-- Fully split scalar CSR row 139025, above 381373. -/
theorem row_139025 : ordinaryPi (FullData.A.row (139025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381373) := ⟨Elkies28.K28Q037.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139025 : Fin 149155) 381373
    Elkies28.K28Q037.datum121.translatedRoot Elkies28.K28Q037.datum122.translatedRoot Elkies28.K28Q037.datum123.translatedRoot
    Elkies28.K28Q037.datum121.exponent Elkies28.K28Q037.datum122.exponent Elkies28.K28Q037.datum123.exponent
    Elkies28.K28Q037.datum121.root Elkies28.K28Q037.datum122.root Elkies28.K28Q037.datum123.root
    32338 32339 32340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum121 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum121 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum122 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum122 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum123 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum123 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139025) =
      [(32338, 2), (32339, 2), (32340, 2)])

/-- Fully split scalar CSR row 139026, above 381439. -/
theorem row_139026 : ordinaryPi (FullData.A.row (139026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381439) := ⟨Elkies28.K28Q037.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139026 : Fin 149155) 381439
    Elkies28.K28Q037.datum126.translatedRoot Elkies28.K28Q037.datum127.translatedRoot Elkies28.K28Q037.datum128.translatedRoot
    Elkies28.K28Q037.datum126.exponent Elkies28.K28Q037.datum127.exponent Elkies28.K28Q037.datum128.exponent
    Elkies28.K28Q037.datum126.root Elkies28.K28Q037.datum127.root Elkies28.K28Q037.datum128.root
    32343 32344 32345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum126 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum126 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum126 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum127 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum127 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum128 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum128 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139026) =
      [(32343, 2), (32344, 2), (32345, 2)])

/-- Fully split scalar CSR row 139027, above 381487. -/
theorem row_139027 : ordinaryPi (FullData.A.row (139027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381487) := ⟨Elkies28.K28Q037.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139027 : Fin 149155) 381487
    Elkies28.K28Q037.datum131.translatedRoot Elkies28.K28Q037.datum132.translatedRoot Elkies28.K28Q037.datum133.translatedRoot
    Elkies28.K28Q037.datum131.exponent Elkies28.K28Q037.datum132.exponent Elkies28.K28Q037.datum133.exponent
    Elkies28.K28Q037.datum131.root Elkies28.K28Q037.datum132.root Elkies28.K28Q037.datum133.root
    32348 32349 32350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum131 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum131 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum132 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum132 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum132 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum133 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum133 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum133 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139027) =
      [(32348, 2), (32349, 2), (32350, 2)])

/-- Fully split scalar CSR row 139028, above 381523. -/
theorem row_139028 : ordinaryPi (FullData.A.row (139028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381523) := ⟨Elkies28.K28Q037.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139028 : Fin 149155) 381523
    Elkies28.K28Q037.datum135.translatedRoot Elkies28.K28Q037.datum136.translatedRoot Elkies28.K28Q037.datum137.translatedRoot
    Elkies28.K28Q037.datum135.exponent Elkies28.K28Q037.datum136.exponent Elkies28.K28Q037.datum137.exponent
    Elkies28.K28Q037.datum135.root Elkies28.K28Q037.datum136.root Elkies28.K28Q037.datum137.root
    32352 32353 32354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum135 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum135 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum136 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum136 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum137 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum137 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139028) =
      [(32352, 2), (32353, 2), (32354, 2)])

/-- Fully split scalar CSR row 139029, above 381527. -/
theorem row_139029 : ordinaryPi (FullData.A.row (139029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381527) := ⟨Elkies28.K28Q037.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139029 : Fin 149155) 381527
    Elkies28.K28Q037.datum138.translatedRoot Elkies28.K28Q037.datum139.translatedRoot Elkies28.K28Q037.datum140.translatedRoot
    Elkies28.K28Q037.datum138.exponent Elkies28.K28Q037.datum139.exponent Elkies28.K28Q037.datum140.exponent
    Elkies28.K28Q037.datum138.root Elkies28.K28Q037.datum139.root Elkies28.K28Q037.datum140.root
    32355 32356 32357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum138 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum138 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum139 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum139 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum140 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum140 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139029) =
      [(32355, 2), (32356, 2), (32357, 2)])

/-- Fully split scalar CSR row 139030, above 381629. -/
theorem row_139030 : ordinaryPi (FullData.A.row (139030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381629) := ⟨Elkies28.K28Q037.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139030 : Fin 149155) 381629
    Elkies28.K28Q037.datum146.translatedRoot Elkies28.K28Q037.datum147.translatedRoot Elkies28.K28Q037.datum148.translatedRoot
    Elkies28.K28Q037.datum146.exponent Elkies28.K28Q037.datum147.exponent Elkies28.K28Q037.datum148.exponent
    Elkies28.K28Q037.datum146.root Elkies28.K28Q037.datum147.root Elkies28.K28Q037.datum148.root
    32363 32364 32365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum146 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum146 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum147 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum147 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum148 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum148 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139030) =
      [(32363, 2), (32364, 2), (32365, 2)])

/-- Fully split scalar CSR row 139031, above 381737. -/
theorem row_139031 : ordinaryPi (FullData.A.row (139031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381737) := ⟨Elkies28.K28Q037.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139031 : Fin 149155) 381737
    Elkies28.K28Q037.datum154.translatedRoot Elkies28.K28Q037.datum155.translatedRoot Elkies28.K28Q037.datum156.translatedRoot
    Elkies28.K28Q037.datum154.exponent Elkies28.K28Q037.datum155.exponent Elkies28.K28Q037.datum156.exponent
    Elkies28.K28Q037.datum154.root Elkies28.K28Q037.datum155.root Elkies28.K28Q037.datum156.root
    32371 32372 32373
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum154 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum154 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum155 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum155 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum156 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum156 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32373, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139031) =
      [(32371, 2), (32372, 2), (32373, 2)])

/-- Fully split scalar CSR row 139032, above 381757. -/
theorem row_139032 : ordinaryPi (FullData.A.row (139032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381757) := ⟨Elkies28.K28Q037.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139032 : Fin 149155) 381757
    Elkies28.K28Q037.datum158.translatedRoot Elkies28.K28Q037.datum159.translatedRoot Elkies28.K28Q037.datum160.translatedRoot
    Elkies28.K28Q037.datum158.exponent Elkies28.K28Q037.datum159.exponent Elkies28.K28Q037.datum160.exponent
    Elkies28.K28Q037.datum158.root Elkies28.K28Q037.datum159.root Elkies28.K28Q037.datum160.root
    32375 32376 32377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum158 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum158 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum159 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum159 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum160 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum160 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139032) =
      [(32375, 2), (32376, 2), (32377, 2)])

/-- Fully split scalar CSR row 139033, above 381791. -/
theorem row_139033 : ordinaryPi (FullData.A.row (139033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381791) := ⟨Elkies28.K28Q037.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139033 : Fin 149155) 381791
    Elkies28.K28Q037.datum161.translatedRoot Elkies28.K28Q037.datum162.translatedRoot Elkies28.K28Q037.datum163.translatedRoot
    Elkies28.K28Q037.datum161.exponent Elkies28.K28Q037.datum162.exponent Elkies28.K28Q037.datum163.exponent
    Elkies28.K28Q037.datum161.root Elkies28.K28Q037.datum162.root Elkies28.K28Q037.datum163.root
    32378 32379 32380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum161 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum161 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum162 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum162 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum163 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum163 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139033) =
      [(32378, 2), (32379, 2), (32380, 2)])

/-- Fully split scalar CSR row 139034, above 381793. -/
theorem row_139034 : ordinaryPi (FullData.A.row (139034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381793) := ⟨Elkies28.K28Q037.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139034 : Fin 149155) 381793
    Elkies28.K28Q037.datum164.translatedRoot Elkies28.K28Q037.datum165.translatedRoot Elkies28.K28Q037.datum166.translatedRoot
    Elkies28.K28Q037.datum164.exponent Elkies28.K28Q037.datum165.exponent Elkies28.K28Q037.datum166.exponent
    Elkies28.K28Q037.datum164.root Elkies28.K28Q037.datum165.root Elkies28.K28Q037.datum166.root
    32381 32382 32383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum164 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum164 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum165 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum165 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum166 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum166 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139034) =
      [(32381, 2), (32382, 2), (32383, 2)])

/-- Fully split scalar CSR row 139035, above 381911. -/
theorem row_139035 : ordinaryPi (FullData.A.row (139035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381911) := ⟨Elkies28.K28Q037.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139035 : Fin 149155) 381911
    Elkies28.K28Q037.datum171.translatedRoot Elkies28.K28Q037.datum172.translatedRoot Elkies28.K28Q037.datum173.translatedRoot
    Elkies28.K28Q037.datum171.exponent Elkies28.K28Q037.datum172.exponent Elkies28.K28Q037.datum173.exponent
    Elkies28.K28Q037.datum171.root Elkies28.K28Q037.datum172.root Elkies28.K28Q037.datum173.root
    32388 32389 32390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum171 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum171 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum171 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum172 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum172 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum172 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum173 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum173 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139035) =
      [(32388, 2), (32389, 2), (32390, 2)])

/-- Fully split scalar CSR row 139036, above 381943. -/
theorem row_139036 : ordinaryPi (FullData.A.row (139036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 381943) := ⟨Elkies28.K28Q037.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139036 : Fin 149155) 381943
    Elkies28.K28Q037.datum175.translatedRoot Elkies28.K28Q037.datum176.translatedRoot Elkies28.K28Q037.datum177.translatedRoot
    Elkies28.K28Q037.datum175.exponent Elkies28.K28Q037.datum176.exponent Elkies28.K28Q037.datum177.exponent
    Elkies28.K28Q037.datum175.root Elkies28.K28Q037.datum176.root Elkies28.K28Q037.datum177.root
    32392 32393 32394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum175 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum175 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum176 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum176 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum177 ∈ Elkies28.K28C161.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum177 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum177 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139036) =
      [(32392, 2), (32393, 2), (32394, 2)])

/-- Fully split scalar CSR row 139037, above 382069. -/
theorem row_139037 : ordinaryPi (FullData.A.row (139037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 382069) := ⟨Elkies28.K28Q037.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139037 : Fin 149155) 382069
    Elkies28.K28Q037.datum185.translatedRoot Elkies28.K28Q037.datum186.translatedRoot Elkies28.K28Q037.datum187.translatedRoot
    Elkies28.K28Q037.datum185.exponent Elkies28.K28Q037.datum186.exponent Elkies28.K28Q037.datum187.exponent
    Elkies28.K28Q037.datum185.root Elkies28.K28Q037.datum186.root Elkies28.K28Q037.datum187.root
    32402 32403 32404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum185 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum185 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum185 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum186 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum186 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum186 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum187 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum187 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum187 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139037) =
      [(32402, 2), (32403, 2), (32404, 2)])

/-- Fully split scalar CSR row 139038, above 382073. -/
theorem row_139038 : ordinaryPi (FullData.A.row (139038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 382073) := ⟨Elkies28.K28Q037.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139038 : Fin 149155) 382073
    Elkies28.K28Q037.datum188.translatedRoot Elkies28.K28Q037.datum189.translatedRoot Elkies28.K28Q037.datum190.translatedRoot
    Elkies28.K28Q037.datum188.exponent Elkies28.K28Q037.datum189.exponent Elkies28.K28Q037.datum190.exponent
    Elkies28.K28Q037.datum188.root Elkies28.K28Q037.datum189.root Elkies28.K28Q037.datum190.root
    32405 32406 32407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum188 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum188 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum189 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum189 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum190 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum190 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139038) =
      [(32405, 2), (32406, 2), (32407, 2)])

/-- Fully split scalar CSR row 139039, above 382171. -/
theorem row_139039 : ordinaryPi (FullData.A.row (139039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 382171) := ⟨Elkies28.K28Q037.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139039 : Fin 149155) 382171
    Elkies28.K28Q037.datum194.translatedRoot Elkies28.K28Q037.datum195.translatedRoot Elkies28.K28Q037.datum196.translatedRoot
    Elkies28.K28Q037.datum194.exponent Elkies28.K28Q037.datum195.exponent Elkies28.K28Q037.datum196.exponent
    Elkies28.K28Q037.datum194.root Elkies28.K28Q037.datum195.root Elkies28.K28Q037.datum196.root
    32411 32412 32413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum194 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum194 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum195 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum195 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum196 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum196 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139039) =
      [(32411, 2), (32412, 2), (32413, 2)])

/-- Fully split scalar CSR row 139040, above 382253. -/
theorem row_139040 : ordinaryPi (FullData.A.row (139040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 382253) := ⟨Elkies28.K28Q037.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139040 : Fin 149155) 382253
    Elkies28.K28Q037.datum199.translatedRoot Elkies28.K28Q037.datum200.translatedRoot Elkies28.K28Q037.datum201.translatedRoot
    Elkies28.K28Q037.datum199.exponent Elkies28.K28Q037.datum200.exponent Elkies28.K28Q037.datum201.exponent
    Elkies28.K28Q037.datum199.root Elkies28.K28Q037.datum200.root Elkies28.K28Q037.datum201.root
    32416 32417 32418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum199 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum199 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum200 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum200 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum201 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum201 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139040) =
      [(32416, 2), (32417, 2), (32418, 2)])

/-- Fully split scalar CSR row 139041, above 382271. -/
theorem row_139041 : ordinaryPi (FullData.A.row (139041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 382271) := ⟨Elkies28.K28Q037.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139041 : Fin 149155) 382271
    Elkies28.K28Q037.datum203.translatedRoot Elkies28.K28Q037.datum204.translatedRoot Elkies28.K28Q037.datum205.translatedRoot
    Elkies28.K28Q037.datum203.exponent Elkies28.K28Q037.datum204.exponent Elkies28.K28Q037.datum205.exponent
    Elkies28.K28Q037.datum203.root Elkies28.K28Q037.datum204.root Elkies28.K28Q037.datum205.root
    32420 32421 32422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum203 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum203 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum204 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum204 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum205 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum205 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139041) =
      [(32420, 2), (32421, 2), (32422, 2)])

/-- Fully split scalar CSR row 139042, above 382427. -/
theorem row_139042 : ordinaryPi (FullData.A.row (139042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 382427) := ⟨Elkies28.K28Q037.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139042 : Fin 149155) 382427
    Elkies28.K28Q037.datum211.translatedRoot Elkies28.K28Q037.datum212.translatedRoot Elkies28.K28Q037.datum213.translatedRoot
    Elkies28.K28Q037.datum211.exponent Elkies28.K28Q037.datum212.exponent Elkies28.K28Q037.datum213.exponent
    Elkies28.K28Q037.datum211.root Elkies28.K28Q037.datum212.root Elkies28.K28Q037.datum213.root
    32428 32429 32430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum211 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum211 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum212 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum212 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum213 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum213 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139042) =
      [(32428, 2), (32429, 2), (32430, 2)])

/-- Fully split scalar CSR row 139043, above 382457. -/
theorem row_139043 : ordinaryPi (FullData.A.row (139043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 382457) := ⟨Elkies28.K28Q037.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139043 : Fin 149155) 382457
    Elkies28.K28Q037.datum215.translatedRoot Elkies28.K28Q037.datum216.translatedRoot Elkies28.K28Q037.datum217.translatedRoot
    Elkies28.K28Q037.datum215.exponent Elkies28.K28Q037.datum216.exponent Elkies28.K28Q037.datum217.exponent
    Elkies28.K28Q037.datum215.root Elkies28.K28Q037.datum216.root Elkies28.K28Q037.datum217.root
    32432 32433 32434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum215 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum215 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum216 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum216 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum217 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum217 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139043) =
      [(32432, 2), (32433, 2), (32434, 2)])

/-- Fully split scalar CSR row 139044, above 382579. -/
theorem row_139044 : ordinaryPi (FullData.A.row (139044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 382579) := ⟨Elkies28.K28Q037.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139044 : Fin 149155) 382579
    Elkies28.K28Q037.datum223.translatedRoot Elkies28.K28Q037.datum224.translatedRoot Elkies28.K28Q037.datum225.translatedRoot
    Elkies28.K28Q037.datum223.exponent Elkies28.K28Q037.datum224.exponent Elkies28.K28Q037.datum225.exponent
    Elkies28.K28Q037.datum223.root Elkies28.K28Q037.datum224.root Elkies28.K28Q037.datum225.root
    32440 32441 32442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum223 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum223 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum224 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum224 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum225 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum225 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139044) =
      [(32440, 2), (32441, 2), (32442, 2)])

/-- Fully split scalar CSR row 139045, above 382663. -/
theorem row_139045 : ordinaryPi (FullData.A.row (139045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 382663) := ⟨Elkies28.K28Q037.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139045 : Fin 149155) 382663
    Elkies28.K28Q037.datum232.translatedRoot Elkies28.K28Q037.datum233.translatedRoot Elkies28.K28Q037.datum234.translatedRoot
    Elkies28.K28Q037.datum232.exponent Elkies28.K28Q037.datum233.exponent Elkies28.K28Q037.datum234.exponent
    Elkies28.K28Q037.datum232.root Elkies28.K28Q037.datum233.root Elkies28.K28Q037.datum234.root
    32449 32450 32451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum232 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum232 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum233 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum233 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum234 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum234 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139045) =
      [(32449, 2), (32450, 2), (32451, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
