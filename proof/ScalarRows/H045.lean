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
/-- Fully split scalar CSR row 138146, above 312251. -/
theorem row_138146 : ordinaryPi (FullData.A.row (138146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312251) := ⟨Elkies28.K28Q023.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138146 : Fin 149155) 312251
    Elkies28.K28Q023.datum340.translatedRoot Elkies28.K28Q023.datum341.translatedRoot Elkies28.K28Q023.datum342.translatedRoot
    Elkies28.K28Q023.datum340.exponent Elkies28.K28Q023.datum341.exponent Elkies28.K28Q023.datum342.exponent
    Elkies28.K28Q023.datum340.root Elkies28.K28Q023.datum341.root Elkies28.K28Q023.datum342.root
    26957 26958 26959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum340 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum340 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum341 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum341 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum342 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum342 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138146) =
      [(26957, 2), (26958, 2), (26959, 2)])

/-- Fully split scalar CSR row 138147, above 312253. -/
theorem row_138147 : ordinaryPi (FullData.A.row (138147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312253) := ⟨Elkies28.K28Q023.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138147 : Fin 149155) 312253
    Elkies28.K28Q023.datum343.translatedRoot Elkies28.K28Q023.datum344.translatedRoot Elkies28.K28Q023.datum345.translatedRoot
    Elkies28.K28Q023.datum343.exponent Elkies28.K28Q023.datum344.exponent Elkies28.K28Q023.datum345.exponent
    Elkies28.K28Q023.datum343.root Elkies28.K28Q023.datum344.root Elkies28.K28Q023.datum345.root
    26960 26961 26962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum343 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum343 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum344 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum344 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum345 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum345 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138147) =
      [(26960, 2), (26961, 2), (26962, 2)])

/-- Fully split scalar CSR row 138148, above 312283. -/
theorem row_138148 : ordinaryPi (FullData.A.row (138148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312283) := ⟨Elkies28.K28Q023.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138148 : Fin 149155) 312283
    Elkies28.K28Q023.datum347.translatedRoot Elkies28.K28Q023.datum348.translatedRoot Elkies28.K28Q023.datum349.translatedRoot
    Elkies28.K28Q023.datum347.exponent Elkies28.K28Q023.datum348.exponent Elkies28.K28Q023.datum349.exponent
    Elkies28.K28Q023.datum347.root Elkies28.K28Q023.datum348.root Elkies28.K28Q023.datum349.root
    26964 26965 26966
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum347 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum347 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum348 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum348 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum349 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum349 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26966, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138148) =
      [(26964, 2), (26965, 2), (26966, 2)])

/-- Fully split scalar CSR row 138149, above 312353. -/
theorem row_138149 : ordinaryPi (FullData.A.row (138149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312353) := ⟨Elkies28.K28Q023.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138149 : Fin 149155) 312353
    Elkies28.K28Q023.datum354.translatedRoot Elkies28.K28Q023.datum355.translatedRoot Elkies28.K28Q023.datum356.translatedRoot
    Elkies28.K28Q023.datum354.exponent Elkies28.K28Q023.datum355.exponent Elkies28.K28Q023.datum356.exponent
    Elkies28.K28Q023.datum354.root Elkies28.K28Q023.datum355.root Elkies28.K28Q023.datum356.root
    26971 26972 26973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum354 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum354 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum355 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum355 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum356 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum356 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138149) =
      [(26971, 2), (26972, 2), (26973, 2)])

/-- Fully split scalar CSR row 138150, above 312401. -/
theorem row_138150 : ordinaryPi (FullData.A.row (138150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312401) := ⟨Elkies28.K28Q023.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138150 : Fin 149155) 312401
    Elkies28.K28Q023.datum359.translatedRoot Elkies28.K28Q023.datum360.translatedRoot Elkies28.K28Q023.datum361.translatedRoot
    Elkies28.K28Q023.datum359.exponent Elkies28.K28Q023.datum360.exponent Elkies28.K28Q023.datum361.exponent
    Elkies28.K28Q023.datum359.root Elkies28.K28Q023.datum360.root Elkies28.K28Q023.datum361.root
    26976 26977 26978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum359 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum359 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum360 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum360 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum361 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum361 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138150) =
      [(26976, 2), (26977, 2), (26978, 2)])

/-- Fully split scalar CSR row 138151, above 312527. -/
theorem row_138151 : ordinaryPi (FullData.A.row (138151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312527) := ⟨Elkies28.K28Q023.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138151 : Fin 149155) 312527
    Elkies28.K28Q023.datum366.translatedRoot Elkies28.K28Q023.datum367.translatedRoot Elkies28.K28Q023.datum368.translatedRoot
    Elkies28.K28Q023.datum366.exponent Elkies28.K28Q023.datum367.exponent Elkies28.K28Q023.datum368.exponent
    Elkies28.K28Q023.datum366.root Elkies28.K28Q023.datum367.root Elkies28.K28Q023.datum368.root
    26983 26984 26985
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum366 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum366 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum367 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum367 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum368 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum368 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26985, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138151) =
      [(26983, 2), (26984, 2), (26985, 2)])

/-- Fully split scalar CSR row 138152, above 312581. -/
theorem row_138152 : ordinaryPi (FullData.A.row (138152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312581) := ⟨Elkies28.K28Q023.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138152 : Fin 149155) 312581
    Elkies28.K28Q023.datum371.translatedRoot Elkies28.K28Q023.datum372.translatedRoot Elkies28.K28Q023.datum373.translatedRoot
    Elkies28.K28Q023.datum371.exponent Elkies28.K28Q023.datum372.exponent Elkies28.K28Q023.datum373.exponent
    Elkies28.K28Q023.datum371.root Elkies28.K28Q023.datum372.root Elkies28.K28Q023.datum373.root
    26988 26989 26990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum371 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum371 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum372 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum372 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum373 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum373 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138152) =
      [(26988, 2), (26989, 2), (26990, 2)])

/-- Fully split scalar CSR row 138153, above 312679. -/
theorem row_138153 : ordinaryPi (FullData.A.row (138153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312679) := ⟨Elkies28.K28Q023.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138153 : Fin 149155) 312679
    Elkies28.K28Q023.datum378.translatedRoot Elkies28.K28Q023.datum379.translatedRoot Elkies28.K28Q023.datum380.translatedRoot
    Elkies28.K28Q023.datum378.exponent Elkies28.K28Q023.datum379.exponent Elkies28.K28Q023.datum380.exponent
    Elkies28.K28Q023.datum378.root Elkies28.K28Q023.datum379.root Elkies28.K28Q023.datum380.root
    26995 26996 26997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum378 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum378 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum379 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum379 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum380 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum380 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138153) =
      [(26995, 2), (26996, 2), (26997, 2)])

/-- Fully split scalar CSR row 138154, above 312703. -/
theorem row_138154 : ordinaryPi (FullData.A.row (138154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312703) := ⟨Elkies28.K28Q023.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138154 : Fin 149155) 312703
    Elkies28.K28Q023.datum381.translatedRoot Elkies28.K28Q023.datum382.translatedRoot Elkies28.K28Q023.datum383.translatedRoot
    Elkies28.K28Q023.datum381.exponent Elkies28.K28Q023.datum382.exponent Elkies28.K28Q023.datum383.exponent
    Elkies28.K28Q023.datum381.root Elkies28.K28Q023.datum382.root Elkies28.K28Q023.datum383.root
    26998 26999 27000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum381 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum381 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum382 ∈ Elkies28.K28C134.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum382 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨26999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum383 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum383 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138154) =
      [(26998, 2), (26999, 2), (27000, 2)])

/-- Fully split scalar CSR row 138155, above 312737. -/
theorem row_138155 : ordinaryPi (FullData.A.row (138155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312737) := ⟨Elkies28.K28Q023.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138155 : Fin 149155) 312737
    Elkies28.K28Q023.datum386.translatedRoot Elkies28.K28Q023.datum387.translatedRoot Elkies28.K28Q023.datum388.translatedRoot
    Elkies28.K28Q023.datum386.exponent Elkies28.K28Q023.datum387.exponent Elkies28.K28Q023.datum388.exponent
    Elkies28.K28Q023.datum386.root Elkies28.K28Q023.datum387.root Elkies28.K28Q023.datum388.root
    27003 27004 27005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum386 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum386 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum387 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum387 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum388 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum388 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138155) =
      [(27003, 2), (27004, 2), (27005, 2)])

/-- Fully split scalar CSR row 138156, above 312743. -/
theorem row_138156 : ordinaryPi (FullData.A.row (138156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312743) := ⟨Elkies28.K28Q023.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138156 : Fin 149155) 312743
    Elkies28.K28Q023.datum389.translatedRoot Elkies28.K28Q023.datum390.translatedRoot Elkies28.K28Q023.datum391.translatedRoot
    Elkies28.K28Q023.datum389.exponent Elkies28.K28Q023.datum390.exponent Elkies28.K28Q023.datum391.exponent
    Elkies28.K28Q023.datum389.root Elkies28.K28Q023.datum390.root Elkies28.K28Q023.datum391.root
    27006 27007 27008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum389 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum389 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum390 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum390 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum391 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum391 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138156) =
      [(27006, 2), (27007, 2), (27008, 2)])

/-- Fully split scalar CSR row 138157, above 312773. -/
theorem row_138157 : ordinaryPi (FullData.A.row (138157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312773) := ⟨Elkies28.K28Q023.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138157 : Fin 149155) 312773
    Elkies28.K28Q023.datum393.translatedRoot Elkies28.K28Q023.datum394.translatedRoot Elkies28.K28Q023.datum395.translatedRoot
    Elkies28.K28Q023.datum393.exponent Elkies28.K28Q023.datum394.exponent Elkies28.K28Q023.datum395.exponent
    Elkies28.K28Q023.datum393.root Elkies28.K28Q023.datum394.root Elkies28.K28Q023.datum395.root
    27010 27011 27012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum393 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum393 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum394 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum394 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum395 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum395 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138157) =
      [(27010, 2), (27011, 2), (27012, 2)])

/-- Fully split scalar CSR row 138158, above 312779. -/
theorem row_138158 : ordinaryPi (FullData.A.row (138158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312779) := ⟨Elkies28.K28Q023.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138158 : Fin 149155) 312779
    Elkies28.K28Q023.datum396.translatedRoot Elkies28.K28Q023.datum397.translatedRoot Elkies28.K28Q023.datum398.translatedRoot
    Elkies28.K28Q023.datum396.exponent Elkies28.K28Q023.datum397.exponent Elkies28.K28Q023.datum398.exponent
    Elkies28.K28Q023.datum396.root Elkies28.K28Q023.datum397.root Elkies28.K28Q023.datum398.root
    27013 27014 27015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum396 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum396 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum397 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum397 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum398 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum398 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138158) =
      [(27013, 2), (27014, 2), (27015, 2)])

/-- Fully split scalar CSR row 138159, above 312839. -/
theorem row_138159 : ordinaryPi (FullData.A.row (138159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312839) := ⟨Elkies28.K28Q023.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138159 : Fin 149155) 312839
    Elkies28.K28Q023.datum399.translatedRoot Elkies28.K28Q024.datum000.translatedRoot Elkies28.K28Q024.datum001.translatedRoot
    Elkies28.K28Q023.datum399.exponent Elkies28.K28Q024.datum000.exponent Elkies28.K28Q024.datum001.exponent
    Elkies28.K28Q023.datum399.root Elkies28.K28Q024.datum000.root Elkies28.K28Q024.datum001.root
    27016 27017 27018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum399 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum399 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum000 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum000 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum001 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum001 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138159) =
      [(27016, 2), (27017, 2), (27018, 2)])

/-- Fully split scalar CSR row 138160, above 312931. -/
theorem row_138160 : ordinaryPi (FullData.A.row (138160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 312931) := ⟨Elkies28.K28Q024.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138160 : Fin 149155) 312931
    Elkies28.K28Q024.datum005.translatedRoot Elkies28.K28Q024.datum006.translatedRoot Elkies28.K28Q024.datum007.translatedRoot
    Elkies28.K28Q024.datum005.exponent Elkies28.K28Q024.datum006.exponent Elkies28.K28Q024.datum007.exponent
    Elkies28.K28Q024.datum005.root Elkies28.K28Q024.datum006.root Elkies28.K28Q024.datum007.root
    27022 27023 27024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum005 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum005 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum006 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum006 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum007 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum007 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138160) =
      [(27022, 2), (27023, 2), (27024, 2)])

/-- Fully split scalar CSR row 138161, above 313081. -/
theorem row_138161 : ordinaryPi (FullData.A.row (138161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313081) := ⟨Elkies28.K28Q024.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138161 : Fin 149155) 313081
    Elkies28.K28Q024.datum015.translatedRoot Elkies28.K28Q024.datum016.translatedRoot Elkies28.K28Q024.datum017.translatedRoot
    Elkies28.K28Q024.datum015.exponent Elkies28.K28Q024.datum016.exponent Elkies28.K28Q024.datum017.exponent
    Elkies28.K28Q024.datum015.root Elkies28.K28Q024.datum016.root Elkies28.K28Q024.datum017.root
    27032 27033 27034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum015 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum015 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum016 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum016 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum017 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum017 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138161) =
      [(27032, 2), (27033, 2), (27034, 2)])

/-- Fully split scalar CSR row 138162, above 313153. -/
theorem row_138162 : ordinaryPi (FullData.A.row (138162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313153) := ⟨Elkies28.K28Q024.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138162 : Fin 149155) 313153
    Elkies28.K28Q024.datum020.translatedRoot Elkies28.K28Q024.datum021.translatedRoot Elkies28.K28Q024.datum022.translatedRoot
    Elkies28.K28Q024.datum020.exponent Elkies28.K28Q024.datum021.exponent Elkies28.K28Q024.datum022.exponent
    Elkies28.K28Q024.datum020.root Elkies28.K28Q024.datum021.root Elkies28.K28Q024.datum022.root
    27037 27038 27039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum020 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum020 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum021 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum021 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum022 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum022 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138162) =
      [(27037, 2), (27038, 2), (27039, 2)])

/-- Fully split scalar CSR row 138163, above 313273. -/
theorem row_138163 : ordinaryPi (FullData.A.row (138163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313273) := ⟨Elkies28.K28Q024.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138163 : Fin 149155) 313273
    Elkies28.K28Q024.datum027.translatedRoot Elkies28.K28Q024.datum028.translatedRoot Elkies28.K28Q024.datum029.translatedRoot
    Elkies28.K28Q024.datum027.exponent Elkies28.K28Q024.datum028.exponent Elkies28.K28Q024.datum029.exponent
    Elkies28.K28Q024.datum027.root Elkies28.K28Q024.datum028.root Elkies28.K28Q024.datum029.root
    27044 27045 27046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum027 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum027 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum027 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum028 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum028 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum028 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum029 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum029 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum029 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138163) =
      [(27044, 2), (27045, 2), (27046, 2)])

/-- Fully split scalar CSR row 138164, above 313477. -/
theorem row_138164 : ordinaryPi (FullData.A.row (138164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313477) := ⟨Elkies28.K28Q024.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138164 : Fin 149155) 313477
    Elkies28.K28Q024.datum039.translatedRoot Elkies28.K28Q024.datum040.translatedRoot Elkies28.K28Q024.datum041.translatedRoot
    Elkies28.K28Q024.datum039.exponent Elkies28.K28Q024.datum040.exponent Elkies28.K28Q024.datum041.exponent
    Elkies28.K28Q024.datum039.root Elkies28.K28Q024.datum040.root Elkies28.K28Q024.datum041.root
    27056 27057 27058
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum039 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum039 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum040 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum040 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum041 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum041 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum041 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27058, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138164) =
      [(27056, 2), (27057, 2), (27058, 2)])

/-- Fully split scalar CSR row 138165, above 313507. -/
theorem row_138165 : ordinaryPi (FullData.A.row (138165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313507) := ⟨Elkies28.K28Q024.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138165 : Fin 149155) 313507
    Elkies28.K28Q024.datum042.translatedRoot Elkies28.K28Q024.datum043.translatedRoot Elkies28.K28Q024.datum044.translatedRoot
    Elkies28.K28Q024.datum042.exponent Elkies28.K28Q024.datum043.exponent Elkies28.K28Q024.datum044.exponent
    Elkies28.K28Q024.datum042.root Elkies28.K28Q024.datum043.root Elkies28.K28Q024.datum044.root
    27059 27060 27061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum042 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum042 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum043 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum043 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum044 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum044 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138165) =
      [(27059, 2), (27060, 2), (27061, 2)])

/-- Fully split scalar CSR row 138166, above 313517. -/
theorem row_138166 : ordinaryPi (FullData.A.row (138166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313517) := ⟨Elkies28.K28Q024.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138166 : Fin 149155) 313517
    Elkies28.K28Q024.datum045.translatedRoot Elkies28.K28Q024.datum046.translatedRoot Elkies28.K28Q024.datum047.translatedRoot
    Elkies28.K28Q024.datum045.exponent Elkies28.K28Q024.datum046.exponent Elkies28.K28Q024.datum047.exponent
    Elkies28.K28Q024.datum045.root Elkies28.K28Q024.datum046.root Elkies28.K28Q024.datum047.root
    27062 27063 27064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum045 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum045 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum045 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum046 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum046 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum047 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum047 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138166) =
      [(27062, 2), (27063, 2), (27064, 2)])

/-- Fully split scalar CSR row 138167, above 313561. -/
theorem row_138167 : ordinaryPi (FullData.A.row (138167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313561) := ⟨Elkies28.K28Q024.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138167 : Fin 149155) 313561
    Elkies28.K28Q024.datum051.translatedRoot Elkies28.K28Q024.datum052.translatedRoot Elkies28.K28Q024.datum053.translatedRoot
    Elkies28.K28Q024.datum051.exponent Elkies28.K28Q024.datum052.exponent Elkies28.K28Q024.datum053.exponent
    Elkies28.K28Q024.datum051.root Elkies28.K28Q024.datum052.root Elkies28.K28Q024.datum053.root
    27068 27069 27070
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum051 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum051 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum052 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum052 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum053 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum053 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27070, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138167) =
      [(27068, 2), (27069, 2), (27070, 2)])

/-- Fully split scalar CSR row 138168, above 313571. -/
theorem row_138168 : ordinaryPi (FullData.A.row (138168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313571) := ⟨Elkies28.K28Q024.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138168 : Fin 149155) 313571
    Elkies28.K28Q024.datum055.translatedRoot Elkies28.K28Q024.datum056.translatedRoot Elkies28.K28Q024.datum057.translatedRoot
    Elkies28.K28Q024.datum055.exponent Elkies28.K28Q024.datum056.exponent Elkies28.K28Q024.datum057.exponent
    Elkies28.K28Q024.datum055.root Elkies28.K28Q024.datum056.root Elkies28.K28Q024.datum057.root
    27072 27073 27074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum055 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum055 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum056 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum056 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum057 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum057 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138168) =
      [(27072, 2), (27073, 2), (27074, 2)])

/-- Fully split scalar CSR row 138169, above 313583. -/
theorem row_138169 : ordinaryPi (FullData.A.row (138169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313583) := ⟨Elkies28.K28Q024.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138169 : Fin 149155) 313583
    Elkies28.K28Q024.datum058.translatedRoot Elkies28.K28Q024.datum059.translatedRoot Elkies28.K28Q024.datum060.translatedRoot
    Elkies28.K28Q024.datum058.exponent Elkies28.K28Q024.datum059.exponent Elkies28.K28Q024.datum060.exponent
    Elkies28.K28Q024.datum058.root Elkies28.K28Q024.datum059.root Elkies28.K28Q024.datum060.root
    27075 27076 27077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum058 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum058 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum059 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum059 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum060 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum060 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138169) =
      [(27075, 2), (27076, 2), (27077, 2)])

/-- Fully split scalar CSR row 138170, above 313699. -/
theorem row_138170 : ordinaryPi (FullData.A.row (138170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313699) := ⟨Elkies28.K28Q024.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138170 : Fin 149155) 313699
    Elkies28.K28Q024.datum066.translatedRoot Elkies28.K28Q024.datum067.translatedRoot Elkies28.K28Q024.datum068.translatedRoot
    Elkies28.K28Q024.datum066.exponent Elkies28.K28Q024.datum067.exponent Elkies28.K28Q024.datum068.exponent
    Elkies28.K28Q024.datum066.root Elkies28.K28Q024.datum067.root Elkies28.K28Q024.datum068.root
    27083 27084 27085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum066 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum066 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum067 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum067 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum068 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum068 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138170) =
      [(27083, 2), (27084, 2), (27085, 2)])

/-- Fully split scalar CSR row 138171, above 313717. -/
theorem row_138171 : ordinaryPi (FullData.A.row (138171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313717) := ⟨Elkies28.K28Q024.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138171 : Fin 149155) 313717
    Elkies28.K28Q024.datum069.translatedRoot Elkies28.K28Q024.datum070.translatedRoot Elkies28.K28Q024.datum071.translatedRoot
    Elkies28.K28Q024.datum069.exponent Elkies28.K28Q024.datum070.exponent Elkies28.K28Q024.datum071.exponent
    Elkies28.K28Q024.datum069.root Elkies28.K28Q024.datum070.root Elkies28.K28Q024.datum071.root
    27086 27087 27088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum069 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum069 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum070 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum070 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum071 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum071 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138171) =
      [(27086, 2), (27087, 2), (27088, 2)])

/-- Fully split scalar CSR row 138172, above 313739. -/
theorem row_138172 : ordinaryPi (FullData.A.row (138172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313739) := ⟨Elkies28.K28Q024.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138172 : Fin 149155) 313739
    Elkies28.K28Q024.datum074.translatedRoot Elkies28.K28Q024.datum075.translatedRoot Elkies28.K28Q024.datum076.translatedRoot
    Elkies28.K28Q024.datum074.exponent Elkies28.K28Q024.datum075.exponent Elkies28.K28Q024.datum076.exponent
    Elkies28.K28Q024.datum074.root Elkies28.K28Q024.datum075.root Elkies28.K28Q024.datum076.root
    27091 27092 27093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum074 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum074 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum075 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum075 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum076 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum076 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138172) =
      [(27091, 2), (27092, 2), (27093, 2)])

/-- Fully split scalar CSR row 138173, above 313763. -/
theorem row_138173 : ordinaryPi (FullData.A.row (138173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313763) := ⟨Elkies28.K28Q024.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138173 : Fin 149155) 313763
    Elkies28.K28Q024.datum078.translatedRoot Elkies28.K28Q024.datum079.translatedRoot Elkies28.K28Q024.datum080.translatedRoot
    Elkies28.K28Q024.datum078.exponent Elkies28.K28Q024.datum079.exponent Elkies28.K28Q024.datum080.exponent
    Elkies28.K28Q024.datum078.root Elkies28.K28Q024.datum079.root Elkies28.K28Q024.datum080.root
    27095 27096 27097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum078 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum078 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum079 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum079 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum080 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum080 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138173) =
      [(27095, 2), (27096, 2), (27097, 2)])

/-- Fully split scalar CSR row 138174, above 313829. -/
theorem row_138174 : ordinaryPi (FullData.A.row (138174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313829) := ⟨Elkies28.K28Q024.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138174 : Fin 149155) 313829
    Elkies28.K28Q024.datum083.translatedRoot Elkies28.K28Q024.datum084.translatedRoot Elkies28.K28Q024.datum085.translatedRoot
    Elkies28.K28Q024.datum083.exponent Elkies28.K28Q024.datum084.exponent Elkies28.K28Q024.datum085.exponent
    Elkies28.K28Q024.datum083.root Elkies28.K28Q024.datum084.root Elkies28.K28Q024.datum085.root
    27100 27101 27102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum083 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum083 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum084 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum084 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum085 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum085 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138174) =
      [(27100, 2), (27101, 2), (27102, 2)])

/-- Fully split scalar CSR row 138175, above 313853. -/
theorem row_138175 : ordinaryPi (FullData.A.row (138175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313853) := ⟨Elkies28.K28Q024.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138175 : Fin 149155) 313853
    Elkies28.K28Q024.datum086.translatedRoot Elkies28.K28Q024.datum087.translatedRoot Elkies28.K28Q024.datum088.translatedRoot
    Elkies28.K28Q024.datum086.exponent Elkies28.K28Q024.datum087.exponent Elkies28.K28Q024.datum088.exponent
    Elkies28.K28Q024.datum086.root Elkies28.K28Q024.datum087.root Elkies28.K28Q024.datum088.root
    27103 27104 27105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum086 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum086 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum087 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum087 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum087 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum088 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum088 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138175) =
      [(27103, 2), (27104, 2), (27105, 2)])

/-- Fully split scalar CSR row 138176, above 313909. -/
theorem row_138176 : ordinaryPi (FullData.A.row (138176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313909) := ⟨Elkies28.K28Q024.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138176 : Fin 149155) 313909
    Elkies28.K28Q024.datum091.translatedRoot Elkies28.K28Q024.datum092.translatedRoot Elkies28.K28Q024.datum093.translatedRoot
    Elkies28.K28Q024.datum091.exponent Elkies28.K28Q024.datum092.exponent Elkies28.K28Q024.datum093.exponent
    Elkies28.K28Q024.datum091.root Elkies28.K28Q024.datum092.root Elkies28.K28Q024.datum093.root
    27108 27109 27110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum091 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum091 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum092 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum092 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum093 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum093 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138176) =
      [(27108, 2), (27109, 2), (27110, 2)])

/-- Fully split scalar CSR row 138177, above 313931. -/
theorem row_138177 : ordinaryPi (FullData.A.row (138177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 313931) := ⟨Elkies28.K28Q024.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138177 : Fin 149155) 313931
    Elkies28.K28Q024.datum094.translatedRoot Elkies28.K28Q024.datum095.translatedRoot Elkies28.K28Q024.datum096.translatedRoot
    Elkies28.K28Q024.datum094.exponent Elkies28.K28Q024.datum095.exponent Elkies28.K28Q024.datum096.exponent
    Elkies28.K28Q024.datum094.root Elkies28.K28Q024.datum095.root Elkies28.K28Q024.datum096.root
    27111 27112 27113
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum094 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum094 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum095 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum095 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum096 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum096 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27113, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138177) =
      [(27111, 2), (27112, 2), (27113, 2)])

/-- Fully split scalar CSR row 138178, above 314161. -/
theorem row_138178 : ordinaryPi (FullData.A.row (138178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314161) := ⟨Elkies28.K28Q024.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138178 : Fin 149155) 314161
    Elkies28.K28Q024.datum109.translatedRoot Elkies28.K28Q024.datum110.translatedRoot Elkies28.K28Q024.datum111.translatedRoot
    Elkies28.K28Q024.datum109.exponent Elkies28.K28Q024.datum110.exponent Elkies28.K28Q024.datum111.exponent
    Elkies28.K28Q024.datum109.root Elkies28.K28Q024.datum110.root Elkies28.K28Q024.datum111.root
    27126 27127 27128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum109 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum109 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum110 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum110 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum111 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum111 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138178) =
      [(27126, 2), (27127, 2), (27128, 2)])

/-- Fully split scalar CSR row 138179, above 314257. -/
theorem row_138179 : ordinaryPi (FullData.A.row (138179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314257) := ⟨Elkies28.K28Q024.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138179 : Fin 149155) 314257
    Elkies28.K28Q024.datum118.translatedRoot Elkies28.K28Q024.datum119.translatedRoot Elkies28.K28Q024.datum120.translatedRoot
    Elkies28.K28Q024.datum118.exponent Elkies28.K28Q024.datum119.exponent Elkies28.K28Q024.datum120.exponent
    Elkies28.K28Q024.datum118.root Elkies28.K28Q024.datum119.root Elkies28.K28Q024.datum120.root
    27135 27136 27137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum118 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum118 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum118 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum119 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum119 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum119 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum120 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum120 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138179) =
      [(27135, 2), (27136, 2), (27137, 2)])

/-- Fully split scalar CSR row 138180, above 314267. -/
theorem row_138180 : ordinaryPi (FullData.A.row (138180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314267) := ⟨Elkies28.K28Q024.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138180 : Fin 149155) 314267
    Elkies28.K28Q024.datum122.translatedRoot Elkies28.K28Q024.datum123.translatedRoot Elkies28.K28Q024.datum124.translatedRoot
    Elkies28.K28Q024.datum122.exponent Elkies28.K28Q024.datum123.exponent Elkies28.K28Q024.datum124.exponent
    Elkies28.K28Q024.datum122.root Elkies28.K28Q024.datum123.root Elkies28.K28Q024.datum124.root
    27139 27140 27141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum122 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum122 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum123 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum123 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum124 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum124 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138180) =
      [(27139, 2), (27140, 2), (27141, 2)])

/-- Fully split scalar CSR row 138181, above 314339. -/
theorem row_138181 : ordinaryPi (FullData.A.row (138181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314339) := ⟨Elkies28.K28Q024.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138181 : Fin 149155) 314339
    Elkies28.K28Q024.datum127.translatedRoot Elkies28.K28Q024.datum128.translatedRoot Elkies28.K28Q024.datum129.translatedRoot
    Elkies28.K28Q024.datum127.exponent Elkies28.K28Q024.datum128.exponent Elkies28.K28Q024.datum129.exponent
    Elkies28.K28Q024.datum127.root Elkies28.K28Q024.datum128.root Elkies28.K28Q024.datum129.root
    27144 27145 27146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum127 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum127 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum128 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum128 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum129 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum129 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138181) =
      [(27144, 2), (27145, 2), (27146, 2)])

/-- Fully split scalar CSR row 138182, above 314351. -/
theorem row_138182 : ordinaryPi (FullData.A.row (138182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314351) := ⟨Elkies28.K28Q024.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138182 : Fin 149155) 314351
    Elkies28.K28Q024.datum130.translatedRoot Elkies28.K28Q024.datum131.translatedRoot Elkies28.K28Q024.datum132.translatedRoot
    Elkies28.K28Q024.datum130.exponent Elkies28.K28Q024.datum131.exponent Elkies28.K28Q024.datum132.exponent
    Elkies28.K28Q024.datum130.root Elkies28.K28Q024.datum131.root Elkies28.K28Q024.datum132.root
    27147 27148 27149
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum130 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum130 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum130 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum131 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum131 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum132 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum132 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum132 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27149, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138182) =
      [(27147, 2), (27148, 2), (27149, 2)])

/-- Fully split scalar CSR row 138183, above 314399. -/
theorem row_138183 : ordinaryPi (FullData.A.row (138183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314399) := ⟨Elkies28.K28Q024.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138183 : Fin 149155) 314399
    Elkies28.K28Q024.datum134.translatedRoot Elkies28.K28Q024.datum135.translatedRoot Elkies28.K28Q024.datum136.translatedRoot
    Elkies28.K28Q024.datum134.exponent Elkies28.K28Q024.datum135.exponent Elkies28.K28Q024.datum136.exponent
    Elkies28.K28Q024.datum134.root Elkies28.K28Q024.datum135.root Elkies28.K28Q024.datum136.root
    27151 27152 27153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum134 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum134 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum134 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum135 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum135 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum136 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum136 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138183) =
      [(27151, 2), (27152, 2), (27153, 2)])

/-- Fully split scalar CSR row 138184, above 314407. -/
theorem row_138184 : ordinaryPi (FullData.A.row (138184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314407) := ⟨Elkies28.K28Q024.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138184 : Fin 149155) 314407
    Elkies28.K28Q024.datum137.translatedRoot Elkies28.K28Q024.datum138.translatedRoot Elkies28.K28Q024.datum139.translatedRoot
    Elkies28.K28Q024.datum137.exponent Elkies28.K28Q024.datum138.exponent Elkies28.K28Q024.datum139.exponent
    Elkies28.K28Q024.datum137.root Elkies28.K28Q024.datum138.root Elkies28.K28Q024.datum139.root
    27154 27155 27156
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum137 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum137 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum138 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum138 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum139 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum139 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27156, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138184) =
      [(27154, 2), (27155, 2), (27156, 2)])

/-- Fully split scalar CSR row 138185, above 314423. -/
theorem row_138185 : ordinaryPi (FullData.A.row (138185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314423) := ⟨Elkies28.K28Q024.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138185 : Fin 149155) 314423
    Elkies28.K28Q024.datum140.translatedRoot Elkies28.K28Q024.datum141.translatedRoot Elkies28.K28Q024.datum142.translatedRoot
    Elkies28.K28Q024.datum140.exponent Elkies28.K28Q024.datum141.exponent Elkies28.K28Q024.datum142.exponent
    Elkies28.K28Q024.datum140.root Elkies28.K28Q024.datum141.root Elkies28.K28Q024.datum142.root
    27157 27158 27159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum140 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum140 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum141 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum141 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum142 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum142 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138185) =
      [(27157, 2), (27158, 2), (27159, 2)])

/-- Fully split scalar CSR row 138186, above 314513. -/
theorem row_138186 : ordinaryPi (FullData.A.row (138186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314513) := ⟨Elkies28.K28Q024.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138186 : Fin 149155) 314513
    Elkies28.K28Q024.datum145.translatedRoot Elkies28.K28Q024.datum146.translatedRoot Elkies28.K28Q024.datum147.translatedRoot
    Elkies28.K28Q024.datum145.exponent Elkies28.K28Q024.datum146.exponent Elkies28.K28Q024.datum147.exponent
    Elkies28.K28Q024.datum145.root Elkies28.K28Q024.datum146.root Elkies28.K28Q024.datum147.root
    27162 27163 27164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum145 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum145 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum146 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum146 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum147 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum147 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138186) =
      [(27162, 2), (27163, 2), (27164, 2)])

/-- Fully split scalar CSR row 138187, above 314527. -/
theorem row_138187 : ordinaryPi (FullData.A.row (138187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314527) := ⟨Elkies28.K28Q024.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138187 : Fin 149155) 314527
    Elkies28.K28Q024.datum148.translatedRoot Elkies28.K28Q024.datum149.translatedRoot Elkies28.K28Q024.datum150.translatedRoot
    Elkies28.K28Q024.datum148.exponent Elkies28.K28Q024.datum149.exponent Elkies28.K28Q024.datum150.exponent
    Elkies28.K28Q024.datum148.root Elkies28.K28Q024.datum149.root Elkies28.K28Q024.datum150.root
    27165 27166 27167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum148 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum148 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum149 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum149 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum150 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum150 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138187) =
      [(27165, 2), (27166, 2), (27167, 2)])

/-- Fully split scalar CSR row 138188, above 314597. -/
theorem row_138188 : ordinaryPi (FullData.A.row (138188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314597) := ⟨Elkies28.K28Q024.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138188 : Fin 149155) 314597
    Elkies28.K28Q024.datum154.translatedRoot Elkies28.K28Q024.datum155.translatedRoot Elkies28.K28Q024.datum156.translatedRoot
    Elkies28.K28Q024.datum154.exponent Elkies28.K28Q024.datum155.exponent Elkies28.K28Q024.datum156.exponent
    Elkies28.K28Q024.datum154.root Elkies28.K28Q024.datum155.root Elkies28.K28Q024.datum156.root
    27171 27172 27173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum154 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum154 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum155 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum155 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum156 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum156 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138188) =
      [(27171, 2), (27172, 2), (27173, 2)])

/-- Fully split scalar CSR row 138189, above 314623. -/
theorem row_138189 : ordinaryPi (FullData.A.row (138189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314623) := ⟨Elkies28.K28Q024.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138189 : Fin 149155) 314623
    Elkies28.K28Q024.datum159.translatedRoot Elkies28.K28Q024.datum160.translatedRoot Elkies28.K28Q024.datum161.translatedRoot
    Elkies28.K28Q024.datum159.exponent Elkies28.K28Q024.datum160.exponent Elkies28.K28Q024.datum161.exponent
    Elkies28.K28Q024.datum159.root Elkies28.K28Q024.datum160.root Elkies28.K28Q024.datum161.root
    27176 27177 27178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum159 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum159 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum160 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum160 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum161 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum161 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138189) =
      [(27176, 2), (27177, 2), (27178, 2)])

/-- Fully split scalar CSR row 138190, above 314771. -/
theorem row_138190 : ordinaryPi (FullData.A.row (138190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314771) := ⟨Elkies28.K28Q024.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138190 : Fin 149155) 314771
    Elkies28.K28Q024.datum168.translatedRoot Elkies28.K28Q024.datum169.translatedRoot Elkies28.K28Q024.datum170.translatedRoot
    Elkies28.K28Q024.datum168.exponent Elkies28.K28Q024.datum169.exponent Elkies28.K28Q024.datum170.exponent
    Elkies28.K28Q024.datum168.root Elkies28.K28Q024.datum169.root Elkies28.K28Q024.datum170.root
    27185 27186 27187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum168 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum168 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum168 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum169 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum169 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum170 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum170 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum170 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138190) =
      [(27185, 2), (27186, 2), (27187, 2)])

/-- Fully split scalar CSR row 138191, above 314807. -/
theorem row_138191 : ordinaryPi (FullData.A.row (138191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314807) := ⟨Elkies28.K28Q024.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138191 : Fin 149155) 314807
    Elkies28.K28Q024.datum171.translatedRoot Elkies28.K28Q024.datum172.translatedRoot Elkies28.K28Q024.datum173.translatedRoot
    Elkies28.K28Q024.datum171.exponent Elkies28.K28Q024.datum172.exponent Elkies28.K28Q024.datum173.exponent
    Elkies28.K28Q024.datum171.root Elkies28.K28Q024.datum172.root Elkies28.K28Q024.datum173.root
    27188 27189 27190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum171 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum171 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum171 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum172 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum172 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum172 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum173 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum173 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138191) =
      [(27188, 2), (27189, 2), (27190, 2)])

/-- Fully split scalar CSR row 138192, above 314813. -/
theorem row_138192 : ordinaryPi (FullData.A.row (138192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314813) := ⟨Elkies28.K28Q024.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138192 : Fin 149155) 314813
    Elkies28.K28Q024.datum174.translatedRoot Elkies28.K28Q024.datum175.translatedRoot Elkies28.K28Q024.datum176.translatedRoot
    Elkies28.K28Q024.datum174.exponent Elkies28.K28Q024.datum175.exponent Elkies28.K28Q024.datum176.exponent
    Elkies28.K28Q024.datum174.root Elkies28.K28Q024.datum175.root Elkies28.K28Q024.datum176.root
    27191 27192 27193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum174 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum174 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum175 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum175 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum176 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum176 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138192) =
      [(27191, 2), (27192, 2), (27193, 2)])

/-- Fully split scalar CSR row 138193, above 314879. -/
theorem row_138193 : ordinaryPi (FullData.A.row (138193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314879) := ⟨Elkies28.K28Q024.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138193 : Fin 149155) 314879
    Elkies28.K28Q024.datum178.translatedRoot Elkies28.K28Q024.datum179.translatedRoot Elkies28.K28Q024.datum180.translatedRoot
    Elkies28.K28Q024.datum178.exponent Elkies28.K28Q024.datum179.exponent Elkies28.K28Q024.datum180.exponent
    Elkies28.K28Q024.datum178.root Elkies28.K28Q024.datum179.root Elkies28.K28Q024.datum180.root
    27195 27196 27197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum178 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum178 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum179 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum179 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum180 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum180 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138193) =
      [(27195, 2), (27196, 2), (27197, 2)])

/-- Fully split scalar CSR row 138194, above 314903. -/
theorem row_138194 : ordinaryPi (FullData.A.row (138194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 314903) := ⟨Elkies28.K28Q024.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138194 : Fin 149155) 314903
    Elkies28.K28Q024.datum181.translatedRoot Elkies28.K28Q024.datum182.translatedRoot Elkies28.K28Q024.datum183.translatedRoot
    Elkies28.K28Q024.datum181.exponent Elkies28.K28Q024.datum182.exponent Elkies28.K28Q024.datum183.exponent
    Elkies28.K28Q024.datum181.root Elkies28.K28Q024.datum182.root Elkies28.K28Q024.datum183.root
    27198 27199 27200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum181 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum181 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum182 ∈ Elkies28.K28C135.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum182 ∈ Elkies28.K28T00N016.rawData := by
        rw [Elkies28.K28T00N016.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum183 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum183 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138194) =
      [(27198, 2), (27199, 2), (27200, 2)])

/-- Fully split scalar CSR row 138195, above 315103. -/
theorem row_138195 : ordinaryPi (FullData.A.row (138195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315103) := ⟨Elkies28.K28Q024.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138195 : Fin 149155) 315103
    Elkies28.K28Q024.datum196.translatedRoot Elkies28.K28Q024.datum197.translatedRoot Elkies28.K28Q024.datum198.translatedRoot
    Elkies28.K28Q024.datum196.exponent Elkies28.K28Q024.datum197.exponent Elkies28.K28Q024.datum198.exponent
    Elkies28.K28Q024.datum196.root Elkies28.K28Q024.datum197.root Elkies28.K28Q024.datum198.root
    27213 27214 27215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum196 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum196 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum197 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum197 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum198 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum198 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138195) =
      [(27213, 2), (27214, 2), (27215, 2)])

/-- Fully split scalar CSR row 138196, above 315127. -/
theorem row_138196 : ordinaryPi (FullData.A.row (138196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315127) := ⟨Elkies28.K28Q024.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138196 : Fin 149155) 315127
    Elkies28.K28Q024.datum200.translatedRoot Elkies28.K28Q024.datum201.translatedRoot Elkies28.K28Q024.datum202.translatedRoot
    Elkies28.K28Q024.datum200.exponent Elkies28.K28Q024.datum201.exponent Elkies28.K28Q024.datum202.exponent
    Elkies28.K28Q024.datum200.root Elkies28.K28Q024.datum201.root Elkies28.K28Q024.datum202.root
    27217 27218 27219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum200 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum200 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum201 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum201 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum202 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum202 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138196) =
      [(27217, 2), (27218, 2), (27219, 2)])

/-- Fully split scalar CSR row 138197, above 315199. -/
theorem row_138197 : ordinaryPi (FullData.A.row (138197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315199) := ⟨Elkies28.K28Q024.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138197 : Fin 149155) 315199
    Elkies28.K28Q024.datum205.translatedRoot Elkies28.K28Q024.datum206.translatedRoot Elkies28.K28Q024.datum207.translatedRoot
    Elkies28.K28Q024.datum205.exponent Elkies28.K28Q024.datum206.exponent Elkies28.K28Q024.datum207.exponent
    Elkies28.K28Q024.datum205.root Elkies28.K28Q024.datum206.root Elkies28.K28Q024.datum207.root
    27222 27223 27224
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum205 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum205 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum206 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum206 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum207 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum207 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27224, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138197) =
      [(27222, 2), (27223, 2), (27224, 2)])

/-- Fully split scalar CSR row 138198, above 315223. -/
theorem row_138198 : ordinaryPi (FullData.A.row (138198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315223) := ⟨Elkies28.K28Q024.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138198 : Fin 149155) 315223
    Elkies28.K28Q024.datum208.translatedRoot Elkies28.K28Q024.datum209.translatedRoot Elkies28.K28Q024.datum210.translatedRoot
    Elkies28.K28Q024.datum208.exponent Elkies28.K28Q024.datum209.exponent Elkies28.K28Q024.datum210.exponent
    Elkies28.K28Q024.datum208.root Elkies28.K28Q024.datum209.root Elkies28.K28Q024.datum210.root
    27225 27226 27227
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum208 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum208 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum209 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum209 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum210 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum210 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27227, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138198) =
      [(27225, 2), (27226, 2), (27227, 2)])

/-- Fully split scalar CSR row 138199, above 315247. -/
theorem row_138199 : ordinaryPi (FullData.A.row (138199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315247) := ⟨Elkies28.K28Q024.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138199 : Fin 149155) 315247
    Elkies28.K28Q024.datum211.translatedRoot Elkies28.K28Q024.datum212.translatedRoot Elkies28.K28Q024.datum213.translatedRoot
    Elkies28.K28Q024.datum211.exponent Elkies28.K28Q024.datum212.exponent Elkies28.K28Q024.datum213.exponent
    Elkies28.K28Q024.datum211.root Elkies28.K28Q024.datum212.root Elkies28.K28Q024.datum213.root
    27228 27229 27230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum211 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum211 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum212 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum212 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum213 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum213 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138199) =
      [(27228, 2), (27229, 2), (27230, 2)])

/-- Fully split scalar CSR row 138200, above 315269. -/
theorem row_138200 : ordinaryPi (FullData.A.row (138200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315269) := ⟨Elkies28.K28Q024.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138200 : Fin 149155) 315269
    Elkies28.K28Q024.datum216.translatedRoot Elkies28.K28Q024.datum217.translatedRoot Elkies28.K28Q024.datum218.translatedRoot
    Elkies28.K28Q024.datum216.exponent Elkies28.K28Q024.datum217.exponent Elkies28.K28Q024.datum218.exponent
    Elkies28.K28Q024.datum216.root Elkies28.K28Q024.datum217.root Elkies28.K28Q024.datum218.root
    27233 27234 27235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum216 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum216 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum217 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum217 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum218 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum218 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138200) =
      [(27233, 2), (27234, 2), (27235, 2)])

/-- Fully split scalar CSR row 138201, above 315313. -/
theorem row_138201 : ordinaryPi (FullData.A.row (138201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315313) := ⟨Elkies28.K28Q024.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138201 : Fin 149155) 315313
    Elkies28.K28Q024.datum220.translatedRoot Elkies28.K28Q024.datum221.translatedRoot Elkies28.K28Q024.datum222.translatedRoot
    Elkies28.K28Q024.datum220.exponent Elkies28.K28Q024.datum221.exponent Elkies28.K28Q024.datum222.exponent
    Elkies28.K28Q024.datum220.root Elkies28.K28Q024.datum221.root Elkies28.K28Q024.datum222.root
    27237 27238 27239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum220 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum220 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum221 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum221 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum222 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum222 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138201) =
      [(27237, 2), (27238, 2), (27239, 2)])

/-- Fully split scalar CSR row 138202, above 315389. -/
theorem row_138202 : ordinaryPi (FullData.A.row (138202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315389) := ⟨Elkies28.K28Q024.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138202 : Fin 149155) 315389
    Elkies28.K28Q024.datum226.translatedRoot Elkies28.K28Q024.datum227.translatedRoot Elkies28.K28Q024.datum228.translatedRoot
    Elkies28.K28Q024.datum226.exponent Elkies28.K28Q024.datum227.exponent Elkies28.K28Q024.datum228.exponent
    Elkies28.K28Q024.datum226.root Elkies28.K28Q024.datum227.root Elkies28.K28Q024.datum228.root
    27243 27244 27245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum226 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum226 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum227 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum227 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum228 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum228 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138202) =
      [(27243, 2), (27244, 2), (27245, 2)])

/-- Fully split scalar CSR row 138203, above 315421. -/
theorem row_138203 : ordinaryPi (FullData.A.row (138203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315421) := ⟨Elkies28.K28Q024.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138203 : Fin 149155) 315421
    Elkies28.K28Q024.datum230.translatedRoot Elkies28.K28Q024.datum231.translatedRoot Elkies28.K28Q024.datum232.translatedRoot
    Elkies28.K28Q024.datum230.exponent Elkies28.K28Q024.datum231.exponent Elkies28.K28Q024.datum232.exponent
    Elkies28.K28Q024.datum230.root Elkies28.K28Q024.datum231.root Elkies28.K28Q024.datum232.root
    27247 27248 27249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum230 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum230 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum231 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum231 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum231 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum232 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum232 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138203) =
      [(27247, 2), (27248, 2), (27249, 2)])

/-- Fully split scalar CSR row 138204, above 315467. -/
theorem row_138204 : ordinaryPi (FullData.A.row (138204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315467) := ⟨Elkies28.K28Q024.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138204 : Fin 149155) 315467
    Elkies28.K28Q024.datum234.translatedRoot Elkies28.K28Q024.datum235.translatedRoot Elkies28.K28Q024.datum236.translatedRoot
    Elkies28.K28Q024.datum234.exponent Elkies28.K28Q024.datum235.exponent Elkies28.K28Q024.datum236.exponent
    Elkies28.K28Q024.datum234.root Elkies28.K28Q024.datum235.root Elkies28.K28Q024.datum236.root
    27251 27252 27253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum234 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum234 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum235 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum235 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum236 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum236 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138204) =
      [(27251, 2), (27252, 2), (27253, 2)])

/-- Fully split scalar CSR row 138205, above 315569. -/
theorem row_138205 : ordinaryPi (FullData.A.row (138205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315569) := ⟨Elkies28.K28Q024.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138205 : Fin 149155) 315569
    Elkies28.K28Q024.datum244.translatedRoot Elkies28.K28Q024.datum245.translatedRoot Elkies28.K28Q024.datum246.translatedRoot
    Elkies28.K28Q024.datum244.exponent Elkies28.K28Q024.datum245.exponent Elkies28.K28Q024.datum246.exponent
    Elkies28.K28Q024.datum244.root Elkies28.K28Q024.datum245.root Elkies28.K28Q024.datum246.root
    27261 27262 27263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum244 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum244 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum245 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum245 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum246 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum246 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138205) =
      [(27261, 2), (27262, 2), (27263, 2)])

/-- Fully split scalar CSR row 138206, above 315631. -/
theorem row_138206 : ordinaryPi (FullData.A.row (138206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315631) := ⟨Elkies28.K28Q024.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138206 : Fin 149155) 315631
    Elkies28.K28Q024.datum249.translatedRoot Elkies28.K28Q024.datum250.translatedRoot Elkies28.K28Q024.datum251.translatedRoot
    Elkies28.K28Q024.datum249.exponent Elkies28.K28Q024.datum250.exponent Elkies28.K28Q024.datum251.exponent
    Elkies28.K28Q024.datum249.root Elkies28.K28Q024.datum250.root Elkies28.K28Q024.datum251.root
    27266 27267 27268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum249 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum249 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum250 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum250 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum251 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum251 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138206) =
      [(27266, 2), (27267, 2), (27268, 2)])

/-- Fully split scalar CSR row 138207, above 315677. -/
theorem row_138207 : ordinaryPi (FullData.A.row (138207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315677) := ⟨Elkies28.K28Q024.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138207 : Fin 149155) 315677
    Elkies28.K28Q024.datum252.translatedRoot Elkies28.K28Q024.datum253.translatedRoot Elkies28.K28Q024.datum254.translatedRoot
    Elkies28.K28Q024.datum252.exponent Elkies28.K28Q024.datum253.exponent Elkies28.K28Q024.datum254.exponent
    Elkies28.K28Q024.datum252.root Elkies28.K28Q024.datum253.root Elkies28.K28Q024.datum254.root
    27269 27270 27271
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum252 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum252 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum253 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum253 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum254 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum254 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27271, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138207) =
      [(27269, 2), (27270, 2), (27271, 2)])

/-- Fully split scalar CSR row 138208, above 315811. -/
theorem row_138208 : ordinaryPi (FullData.A.row (138208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315811) := ⟨Elkies28.K28Q024.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138208 : Fin 149155) 315811
    Elkies28.K28Q024.datum261.translatedRoot Elkies28.K28Q024.datum262.translatedRoot Elkies28.K28Q024.datum263.translatedRoot
    Elkies28.K28Q024.datum261.exponent Elkies28.K28Q024.datum262.exponent Elkies28.K28Q024.datum263.exponent
    Elkies28.K28Q024.datum261.root Elkies28.K28Q024.datum262.root Elkies28.K28Q024.datum263.root
    27278 27279 27280
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum261 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum261 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum262 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum262 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum262 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum263 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum263 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum263 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27280, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138208) =
      [(27278, 2), (27279, 2), (27280, 2)])

/-- Fully split scalar CSR row 138209, above 315883. -/
theorem row_138209 : ordinaryPi (FullData.A.row (138209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315883) := ⟨Elkies28.K28Q024.datum265.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138209 : Fin 149155) 315883
    Elkies28.K28Q024.datum265.translatedRoot Elkies28.K28Q024.datum266.translatedRoot Elkies28.K28Q024.datum267.translatedRoot
    Elkies28.K28Q024.datum265.exponent Elkies28.K28Q024.datum266.exponent Elkies28.K28Q024.datum267.exponent
    Elkies28.K28Q024.datum265.root Elkies28.K28Q024.datum266.root Elkies28.K28Q024.datum267.root
    27282 27283 27284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum265 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum265 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum266 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum266 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum267 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum267 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138209) =
      [(27282, 2), (27283, 2), (27284, 2)])

/-- Fully split scalar CSR row 138210, above 315967. -/
theorem row_138210 : ordinaryPi (FullData.A.row (138210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 315967) := ⟨Elkies28.K28Q024.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138210 : Fin 149155) 315967
    Elkies28.K28Q024.datum273.translatedRoot Elkies28.K28Q024.datum274.translatedRoot Elkies28.K28Q024.datum275.translatedRoot
    Elkies28.K28Q024.datum273.exponent Elkies28.K28Q024.datum274.exponent Elkies28.K28Q024.datum275.exponent
    Elkies28.K28Q024.datum273.root Elkies28.K28Q024.datum274.root Elkies28.K28Q024.datum275.root
    27290 27291 27292
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum273 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum273 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum274 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum274 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum275 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum275 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27292, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138210) =
      [(27290, 2), (27291, 2), (27292, 2)])

/-- Fully split scalar CSR row 138211, above 316031. -/
theorem row_138211 : ordinaryPi (FullData.A.row (138211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316031) := ⟨Elkies28.K28Q024.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138211 : Fin 149155) 316031
    Elkies28.K28Q024.datum278.translatedRoot Elkies28.K28Q024.datum279.translatedRoot Elkies28.K28Q024.datum280.translatedRoot
    Elkies28.K28Q024.datum278.exponent Elkies28.K28Q024.datum279.exponent Elkies28.K28Q024.datum280.exponent
    Elkies28.K28Q024.datum278.root Elkies28.K28Q024.datum279.root Elkies28.K28Q024.datum280.root
    27295 27296 27297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum278 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum278 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum279 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum279 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum280 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum280 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138211) =
      [(27295, 2), (27296, 2), (27297, 2)])

/-- Fully split scalar CSR row 138212, above 316051. -/
theorem row_138212 : ordinaryPi (FullData.A.row (138212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316051) := ⟨Elkies28.K28Q024.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138212 : Fin 149155) 316051
    Elkies28.K28Q024.datum283.translatedRoot Elkies28.K28Q024.datum284.translatedRoot Elkies28.K28Q024.datum285.translatedRoot
    Elkies28.K28Q024.datum283.exponent Elkies28.K28Q024.datum284.exponent Elkies28.K28Q024.datum285.exponent
    Elkies28.K28Q024.datum283.root Elkies28.K28Q024.datum284.root Elkies28.K28Q024.datum285.root
    27300 27301 27302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum283 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum283 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum284 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum284 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum285 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum285 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138212) =
      [(27300, 2), (27301, 2), (27302, 2)])

/-- Fully split scalar CSR row 138213, above 316067. -/
theorem row_138213 : ordinaryPi (FullData.A.row (138213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316067) := ⟨Elkies28.K28Q024.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138213 : Fin 149155) 316067
    Elkies28.K28Q024.datum286.translatedRoot Elkies28.K28Q024.datum287.translatedRoot Elkies28.K28Q024.datum288.translatedRoot
    Elkies28.K28Q024.datum286.exponent Elkies28.K28Q024.datum287.exponent Elkies28.K28Q024.datum288.exponent
    Elkies28.K28Q024.datum286.root Elkies28.K28Q024.datum287.root Elkies28.K28Q024.datum288.root
    27303 27304 27305
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum286 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum286 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum287 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum287 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum287 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum288 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum288 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27305, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138213) =
      [(27303, 2), (27304, 2), (27305, 2)])

/-- Fully split scalar CSR row 138214, above 316139. -/
theorem row_138214 : ordinaryPi (FullData.A.row (138214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316139) := ⟨Elkies28.K28Q024.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138214 : Fin 149155) 316139
    Elkies28.K28Q024.datum292.translatedRoot Elkies28.K28Q024.datum293.translatedRoot Elkies28.K28Q024.datum294.translatedRoot
    Elkies28.K28Q024.datum292.exponent Elkies28.K28Q024.datum293.exponent Elkies28.K28Q024.datum294.exponent
    Elkies28.K28Q024.datum292.root Elkies28.K28Q024.datum293.root Elkies28.K28Q024.datum294.root
    27309 27310 27311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum292 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum292 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum293 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum293 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum294 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum294 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138214) =
      [(27309, 2), (27310, 2), (27311, 2)])

/-- Fully split scalar CSR row 138215, above 316223. -/
theorem row_138215 : ordinaryPi (FullData.A.row (138215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316223) := ⟨Elkies28.K28Q024.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138215 : Fin 149155) 316223
    Elkies28.K28Q024.datum299.translatedRoot Elkies28.K28Q024.datum300.translatedRoot Elkies28.K28Q024.datum301.translatedRoot
    Elkies28.K28Q024.datum299.exponent Elkies28.K28Q024.datum300.exponent Elkies28.K28Q024.datum301.exponent
    Elkies28.K28Q024.datum299.root Elkies28.K28Q024.datum300.root Elkies28.K28Q024.datum301.root
    27316 27317 27318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum299 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum299 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum300 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum300 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum301 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum301 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138215) =
      [(27316, 2), (27317, 2), (27318, 2)])

/-- Fully split scalar CSR row 138216, above 316243. -/
theorem row_138216 : ordinaryPi (FullData.A.row (138216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316243) := ⟨Elkies28.K28Q024.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138216 : Fin 149155) 316243
    Elkies28.K28Q024.datum303.translatedRoot Elkies28.K28Q024.datum304.translatedRoot Elkies28.K28Q024.datum305.translatedRoot
    Elkies28.K28Q024.datum303.exponent Elkies28.K28Q024.datum304.exponent Elkies28.K28Q024.datum305.exponent
    Elkies28.K28Q024.datum303.root Elkies28.K28Q024.datum304.root Elkies28.K28Q024.datum305.root
    27320 27321 27322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum303 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum303 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum304 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum304 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum305 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum305 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138216) =
      [(27320, 2), (27321, 2), (27322, 2)])

/-- Fully split scalar CSR row 138217, above 316301. -/
theorem row_138217 : ordinaryPi (FullData.A.row (138217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316301) := ⟨Elkies28.K28Q024.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138217 : Fin 149155) 316301
    Elkies28.K28Q024.datum308.translatedRoot Elkies28.K28Q024.datum309.translatedRoot Elkies28.K28Q024.datum310.translatedRoot
    Elkies28.K28Q024.datum308.exponent Elkies28.K28Q024.datum309.exponent Elkies28.K28Q024.datum310.exponent
    Elkies28.K28Q024.datum308.root Elkies28.K28Q024.datum309.root Elkies28.K28Q024.datum310.root
    27325 27326 27327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum308 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum308 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum309 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum309 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum310 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum310 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138217) =
      [(27325, 2), (27326, 2), (27327, 2)])

/-- Fully split scalar CSR row 138218, above 316499. -/
theorem row_138218 : ordinaryPi (FullData.A.row (138218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316499) := ⟨Elkies28.K28Q024.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138218 : Fin 149155) 316499
    Elkies28.K28Q024.datum323.translatedRoot Elkies28.K28Q024.datum324.translatedRoot Elkies28.K28Q024.datum325.translatedRoot
    Elkies28.K28Q024.datum323.exponent Elkies28.K28Q024.datum324.exponent Elkies28.K28Q024.datum325.exponent
    Elkies28.K28Q024.datum323.root Elkies28.K28Q024.datum324.root Elkies28.K28Q024.datum325.root
    27340 27341 27342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum323 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum323 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum324 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum324 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum325 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum325 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138218) =
      [(27340, 2), (27341, 2), (27342, 2)])

/-- Fully split scalar CSR row 138219, above 316649. -/
theorem row_138219 : ordinaryPi (FullData.A.row (138219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316649) := ⟨Elkies28.K28Q024.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138219 : Fin 149155) 316649
    Elkies28.K28Q024.datum334.translatedRoot Elkies28.K28Q024.datum335.translatedRoot Elkies28.K28Q024.datum336.translatedRoot
    Elkies28.K28Q024.datum334.exponent Elkies28.K28Q024.datum335.exponent Elkies28.K28Q024.datum336.exponent
    Elkies28.K28Q024.datum334.root Elkies28.K28Q024.datum335.root Elkies28.K28Q024.datum336.root
    27351 27352 27353
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum334 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum334 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum335 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum335 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum336 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum336 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27353, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138219) =
      [(27351, 2), (27352, 2), (27353, 2)])

/-- Fully split scalar CSR row 138220, above 316681. -/
theorem row_138220 : ordinaryPi (FullData.A.row (138220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316681) := ⟨Elkies28.K28Q024.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138220 : Fin 149155) 316681
    Elkies28.K28Q024.datum337.translatedRoot Elkies28.K28Q024.datum338.translatedRoot Elkies28.K28Q024.datum339.translatedRoot
    Elkies28.K28Q024.datum337.exponent Elkies28.K28Q024.datum338.exponent Elkies28.K28Q024.datum339.exponent
    Elkies28.K28Q024.datum337.root Elkies28.K28Q024.datum338.root Elkies28.K28Q024.datum339.root
    27354 27355 27356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum337 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum337 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum338 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum338 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum339 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum339 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138220) =
      [(27354, 2), (27355, 2), (27356, 2)])

/-- Fully split scalar CSR row 138221, above 316753. -/
theorem row_138221 : ordinaryPi (FullData.A.row (138221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316753) := ⟨Elkies28.K28Q024.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138221 : Fin 149155) 316753
    Elkies28.K28Q024.datum345.translatedRoot Elkies28.K28Q024.datum346.translatedRoot Elkies28.K28Q024.datum347.translatedRoot
    Elkies28.K28Q024.datum345.exponent Elkies28.K28Q024.datum346.exponent Elkies28.K28Q024.datum347.exponent
    Elkies28.K28Q024.datum345.root Elkies28.K28Q024.datum346.root Elkies28.K28Q024.datum347.root
    27362 27363 27364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum345 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum345 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum346 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum346 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum347 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum347 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138221) =
      [(27362, 2), (27363, 2), (27364, 2)])

/-- Fully split scalar CSR row 138222, above 316793. -/
theorem row_138222 : ordinaryPi (FullData.A.row (138222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316793) := ⟨Elkies28.K28Q024.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138222 : Fin 149155) 316793
    Elkies28.K28Q024.datum350.translatedRoot Elkies28.K28Q024.datum351.translatedRoot Elkies28.K28Q024.datum352.translatedRoot
    Elkies28.K28Q024.datum350.exponent Elkies28.K28Q024.datum351.exponent Elkies28.K28Q024.datum352.exponent
    Elkies28.K28Q024.datum350.root Elkies28.K28Q024.datum351.root Elkies28.K28Q024.datum352.root
    27367 27368 27369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum350 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum350 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum351 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum351 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum352 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum352 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138222) =
      [(27367, 2), (27368, 2), (27369, 2)])

/-- Fully split scalar CSR row 138223, above 316819. -/
theorem row_138223 : ordinaryPi (FullData.A.row (138223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316819) := ⟨Elkies28.K28Q024.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138223 : Fin 149155) 316819
    Elkies28.K28Q024.datum353.translatedRoot Elkies28.K28Q024.datum354.translatedRoot Elkies28.K28Q024.datum355.translatedRoot
    Elkies28.K28Q024.datum353.exponent Elkies28.K28Q024.datum354.exponent Elkies28.K28Q024.datum355.exponent
    Elkies28.K28Q024.datum353.root Elkies28.K28Q024.datum354.root Elkies28.K28Q024.datum355.root
    27370 27371 27372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum353 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum353 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum353 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum354 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum354 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum355 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum355 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138223) =
      [(27370, 2), (27371, 2), (27372, 2)])

/-- Fully split scalar CSR row 138224, above 316847. -/
theorem row_138224 : ordinaryPi (FullData.A.row (138224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316847) := ⟨Elkies28.K28Q024.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138224 : Fin 149155) 316847
    Elkies28.K28Q024.datum356.translatedRoot Elkies28.K28Q024.datum357.translatedRoot Elkies28.K28Q024.datum358.translatedRoot
    Elkies28.K28Q024.datum356.exponent Elkies28.K28Q024.datum357.exponent Elkies28.K28Q024.datum358.exponent
    Elkies28.K28Q024.datum356.root Elkies28.K28Q024.datum357.root Elkies28.K28Q024.datum358.root
    27373 27374 27375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum356 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum356 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum357 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum357 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum358 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum358 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138224) =
      [(27373, 2), (27374, 2), (27375, 2)])

/-- Fully split scalar CSR row 138225, above 316951. -/
theorem row_138225 : ordinaryPi (FullData.A.row (138225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316951) := ⟨Elkies28.K28Q024.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138225 : Fin 149155) 316951
    Elkies28.K28Q024.datum363.translatedRoot Elkies28.K28Q024.datum364.translatedRoot Elkies28.K28Q024.datum365.translatedRoot
    Elkies28.K28Q024.datum363.exponent Elkies28.K28Q024.datum364.exponent Elkies28.K28Q024.datum365.exponent
    Elkies28.K28Q024.datum363.root Elkies28.K28Q024.datum364.root Elkies28.K28Q024.datum365.root
    27380 27381 27382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum363 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum363 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum364 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum364 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum365 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum365 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138225) =
      [(27380, 2), (27381, 2), (27382, 2)])

/-- Fully split scalar CSR row 138226, above 316961. -/
theorem row_138226 : ordinaryPi (FullData.A.row (138226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 316961) := ⟨Elkies28.K28Q024.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138226 : Fin 149155) 316961
    Elkies28.K28Q024.datum366.translatedRoot Elkies28.K28Q024.datum367.translatedRoot Elkies28.K28Q024.datum368.translatedRoot
    Elkies28.K28Q024.datum366.exponent Elkies28.K28Q024.datum367.exponent Elkies28.K28Q024.datum368.exponent
    Elkies28.K28Q024.datum366.root Elkies28.K28Q024.datum367.root Elkies28.K28Q024.datum368.root
    27383 27384 27385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum366 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum366 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum367 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum367 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum368 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum368 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138226) =
      [(27383, 2), (27384, 2), (27385, 2)])

/-- Fully split scalar CSR row 138227, above 317029. -/
theorem row_138227 : ordinaryPi (FullData.A.row (138227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317029) := ⟨Elkies28.K28Q024.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138227 : Fin 149155) 317029
    Elkies28.K28Q024.datum371.translatedRoot Elkies28.K28Q024.datum372.translatedRoot Elkies28.K28Q024.datum373.translatedRoot
    Elkies28.K28Q024.datum371.exponent Elkies28.K28Q024.datum372.exponent Elkies28.K28Q024.datum373.exponent
    Elkies28.K28Q024.datum371.root Elkies28.K28Q024.datum372.root Elkies28.K28Q024.datum373.root
    27388 27389 27390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum371 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum371 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum372 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum372 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum373 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum373 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138227) =
      [(27388, 2), (27389, 2), (27390, 2)])

/-- Fully split scalar CSR row 138228, above 317063. -/
theorem row_138228 : ordinaryPi (FullData.A.row (138228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317063) := ⟨Elkies28.K28Q024.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138228 : Fin 149155) 317063
    Elkies28.K28Q024.datum375.translatedRoot Elkies28.K28Q024.datum376.translatedRoot Elkies28.K28Q024.datum377.translatedRoot
    Elkies28.K28Q024.datum375.exponent Elkies28.K28Q024.datum376.exponent Elkies28.K28Q024.datum377.exponent
    Elkies28.K28Q024.datum375.root Elkies28.K28Q024.datum376.root Elkies28.K28Q024.datum377.root
    27392 27393 27394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum375 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum375 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum376 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum376 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum377 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum377 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138228) =
      [(27392, 2), (27393, 2), (27394, 2)])

/-- Fully split scalar CSR row 138229, above 317087. -/
theorem row_138229 : ordinaryPi (FullData.A.row (138229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317087) := ⟨Elkies28.K28Q024.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138229 : Fin 149155) 317087
    Elkies28.K28Q024.datum378.translatedRoot Elkies28.K28Q024.datum379.translatedRoot Elkies28.K28Q024.datum380.translatedRoot
    Elkies28.K28Q024.datum378.exponent Elkies28.K28Q024.datum379.exponent Elkies28.K28Q024.datum380.exponent
    Elkies28.K28Q024.datum378.root Elkies28.K28Q024.datum379.root Elkies28.K28Q024.datum380.root
    27395 27396 27397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum378 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum378 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum379 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum379 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum380 ∈ Elkies28.K28C136.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum380 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138229) =
      [(27395, 2), (27396, 2), (27397, 2)])

/-- Fully split scalar CSR row 138230, above 317227. -/
theorem row_138230 : ordinaryPi (FullData.A.row (138230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317227) := ⟨Elkies28.K28Q024.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138230 : Fin 149155) 317227
    Elkies28.K28Q024.datum385.translatedRoot Elkies28.K28Q024.datum386.translatedRoot Elkies28.K28Q024.datum387.translatedRoot
    Elkies28.K28Q024.datum385.exponent Elkies28.K28Q024.datum386.exponent Elkies28.K28Q024.datum387.exponent
    Elkies28.K28Q024.datum385.root Elkies28.K28Q024.datum386.root Elkies28.K28Q024.datum387.root
    27402 27403 27404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum385 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum385 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum386 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum386 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum387 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum387 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138230) =
      [(27402, 2), (27403, 2), (27404, 2)])

/-- Fully split scalar CSR row 138231, above 317353. -/
theorem row_138231 : ordinaryPi (FullData.A.row (138231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317353) := ⟨Elkies28.K28Q024.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138231 : Fin 149155) 317353
    Elkies28.K28Q024.datum394.translatedRoot Elkies28.K28Q024.datum395.translatedRoot Elkies28.K28Q024.datum396.translatedRoot
    Elkies28.K28Q024.datum394.exponent Elkies28.K28Q024.datum395.exponent Elkies28.K28Q024.datum396.exponent
    Elkies28.K28Q024.datum394.root Elkies28.K28Q024.datum395.root Elkies28.K28Q024.datum396.root
    27411 27412 27413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum394 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum394 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum395 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum395 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum396 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum396 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138231) =
      [(27411, 2), (27412, 2), (27413, 2)])

/-- Fully split scalar CSR row 138232, above 317363. -/
theorem row_138232 : ordinaryPi (FullData.A.row (138232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317363) := ⟨Elkies28.K28Q024.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138232 : Fin 149155) 317363
    Elkies28.K28Q024.datum397.translatedRoot Elkies28.K28Q024.datum398.translatedRoot Elkies28.K28Q024.datum399.translatedRoot
    Elkies28.K28Q024.datum397.exponent Elkies28.K28Q024.datum398.exponent Elkies28.K28Q024.datum399.exponent
    Elkies28.K28Q024.datum397.root Elkies28.K28Q024.datum398.root Elkies28.K28Q024.datum399.root
    27414 27415 27416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum397 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum397 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum398 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum398 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum399 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum399 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q024.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138232) =
      [(27414, 2), (27415, 2), (27416, 2)])

/-- Fully split scalar CSR row 138233, above 317489. -/
theorem row_138233 : ordinaryPi (FullData.A.row (138233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317489) := ⟨Elkies28.K28Q025.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138233 : Fin 149155) 317489
    Elkies28.K28Q025.datum005.translatedRoot Elkies28.K28Q025.datum006.translatedRoot Elkies28.K28Q025.datum007.translatedRoot
    Elkies28.K28Q025.datum005.exponent Elkies28.K28Q025.datum006.exponent Elkies28.K28Q025.datum007.exponent
    Elkies28.K28Q025.datum005.root Elkies28.K28Q025.datum006.root Elkies28.K28Q025.datum007.root
    27422 27423 27424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum005 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum005 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum006 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum006 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum007 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum007 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138233) =
      [(27422, 2), (27423, 2), (27424, 2)])

/-- Fully split scalar CSR row 138234, above 317503. -/
theorem row_138234 : ordinaryPi (FullData.A.row (138234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317503) := ⟨Elkies28.K28Q025.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138234 : Fin 149155) 317503
    Elkies28.K28Q025.datum009.translatedRoot Elkies28.K28Q025.datum010.translatedRoot Elkies28.K28Q025.datum011.translatedRoot
    Elkies28.K28Q025.datum009.exponent Elkies28.K28Q025.datum010.exponent Elkies28.K28Q025.datum011.exponent
    Elkies28.K28Q025.datum009.root Elkies28.K28Q025.datum010.root Elkies28.K28Q025.datum011.root
    27426 27427 27428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum009 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum009 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum010 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum010 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum011 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum011 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138234) =
      [(27426, 2), (27427, 2), (27428, 2)])

/-- Fully split scalar CSR row 138235, above 317539. -/
theorem row_138235 : ordinaryPi (FullData.A.row (138235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317539) := ⟨Elkies28.K28Q025.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138235 : Fin 149155) 317539
    Elkies28.K28Q025.datum012.translatedRoot Elkies28.K28Q025.datum013.translatedRoot Elkies28.K28Q025.datum014.translatedRoot
    Elkies28.K28Q025.datum012.exponent Elkies28.K28Q025.datum013.exponent Elkies28.K28Q025.datum014.exponent
    Elkies28.K28Q025.datum012.root Elkies28.K28Q025.datum013.root Elkies28.K28Q025.datum014.root
    27429 27430 27431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum012 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum012 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum013 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum013 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum014 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum014 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138235) =
      [(27429, 2), (27430, 2), (27431, 2)])

/-- Fully split scalar CSR row 138236, above 317563. -/
theorem row_138236 : ordinaryPi (FullData.A.row (138236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317563) := ⟨Elkies28.K28Q025.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138236 : Fin 149155) 317563
    Elkies28.K28Q025.datum015.translatedRoot Elkies28.K28Q025.datum016.translatedRoot Elkies28.K28Q025.datum017.translatedRoot
    Elkies28.K28Q025.datum015.exponent Elkies28.K28Q025.datum016.exponent Elkies28.K28Q025.datum017.exponent
    Elkies28.K28Q025.datum015.root Elkies28.K28Q025.datum016.root Elkies28.K28Q025.datum017.root
    27432 27433 27434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum015 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum015 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum016 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum016 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum017 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum017 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138236) =
      [(27432, 2), (27433, 2), (27434, 2)])

/-- Fully split scalar CSR row 138237, above 317591. -/
theorem row_138237 : ordinaryPi (FullData.A.row (138237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317591) := ⟨Elkies28.K28Q025.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138237 : Fin 149155) 317591
    Elkies28.K28Q025.datum019.translatedRoot Elkies28.K28Q025.datum020.translatedRoot Elkies28.K28Q025.datum021.translatedRoot
    Elkies28.K28Q025.datum019.exponent Elkies28.K28Q025.datum020.exponent Elkies28.K28Q025.datum021.exponent
    Elkies28.K28Q025.datum019.root Elkies28.K28Q025.datum020.root Elkies28.K28Q025.datum021.root
    27436 27437 27438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum019 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum019 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum020 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum020 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum021 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum021 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138237) =
      [(27436, 2), (27437, 2), (27438, 2)])

/-- Fully split scalar CSR row 138238, above 317593. -/
theorem row_138238 : ordinaryPi (FullData.A.row (138238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317593) := ⟨Elkies28.K28Q025.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138238 : Fin 149155) 317593
    Elkies28.K28Q025.datum022.translatedRoot Elkies28.K28Q025.datum023.translatedRoot Elkies28.K28Q025.datum024.translatedRoot
    Elkies28.K28Q025.datum022.exponent Elkies28.K28Q025.datum023.exponent Elkies28.K28Q025.datum024.exponent
    Elkies28.K28Q025.datum022.root Elkies28.K28Q025.datum023.root Elkies28.K28Q025.datum024.root
    27439 27440 27441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum022 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum022 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum023 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum023 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum024 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum024 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138238) =
      [(27439, 2), (27440, 2), (27441, 2)])

/-- Fully split scalar CSR row 138239, above 317777. -/
theorem row_138239 : ordinaryPi (FullData.A.row (138239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317777) := ⟨Elkies28.K28Q025.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138239 : Fin 149155) 317777
    Elkies28.K28Q025.datum037.translatedRoot Elkies28.K28Q025.datum038.translatedRoot Elkies28.K28Q025.datum039.translatedRoot
    Elkies28.K28Q025.datum037.exponent Elkies28.K28Q025.datum038.exponent Elkies28.K28Q025.datum039.exponent
    Elkies28.K28Q025.datum037.root Elkies28.K28Q025.datum038.root Elkies28.K28Q025.datum039.root
    27454 27455 27456
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum037 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum037 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum038 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum038 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum039 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum039 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27456, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138239) =
      [(27454, 2), (27455, 2), (27456, 2)])

/-- Fully split scalar CSR row 138240, above 317923. -/
theorem row_138240 : ordinaryPi (FullData.A.row (138240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317923) := ⟨Elkies28.K28Q025.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138240 : Fin 149155) 317923
    Elkies28.K28Q025.datum046.translatedRoot Elkies28.K28Q025.datum047.translatedRoot Elkies28.K28Q025.datum048.translatedRoot
    Elkies28.K28Q025.datum046.exponent Elkies28.K28Q025.datum047.exponent Elkies28.K28Q025.datum048.exponent
    Elkies28.K28Q025.datum046.root Elkies28.K28Q025.datum047.root Elkies28.K28Q025.datum048.root
    27463 27464 27465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum046 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum046 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum047 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum047 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum048 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum048 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138240) =
      [(27463, 2), (27464, 2), (27465, 2)])

/-- Fully split scalar CSR row 138241, above 317969. -/
theorem row_138241 : ordinaryPi (FullData.A.row (138241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 317969) := ⟨Elkies28.K28Q025.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138241 : Fin 149155) 317969
    Elkies28.K28Q025.datum051.translatedRoot Elkies28.K28Q025.datum052.translatedRoot Elkies28.K28Q025.datum053.translatedRoot
    Elkies28.K28Q025.datum051.exponent Elkies28.K28Q025.datum052.exponent Elkies28.K28Q025.datum053.exponent
    Elkies28.K28Q025.datum051.root Elkies28.K28Q025.datum052.root Elkies28.K28Q025.datum053.root
    27468 27469 27470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum051 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum051 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum052 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum052 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum053 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum053 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138241) =
      [(27468, 2), (27469, 2), (27470, 2)])

/-- Fully split scalar CSR row 138242, above 318001. -/
theorem row_138242 : ordinaryPi (FullData.A.row (138242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 318001) := ⟨Elkies28.K28Q025.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138242 : Fin 149155) 318001
    Elkies28.K28Q025.datum056.translatedRoot Elkies28.K28Q025.datum057.translatedRoot Elkies28.K28Q025.datum058.translatedRoot
    Elkies28.K28Q025.datum056.exponent Elkies28.K28Q025.datum057.exponent Elkies28.K28Q025.datum058.exponent
    Elkies28.K28Q025.datum056.root Elkies28.K28Q025.datum057.root Elkies28.K28Q025.datum058.root
    27473 27474 27475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum056 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum056 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum057 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum057 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum058 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum058 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138242) =
      [(27473, 2), (27474, 2), (27475, 2)])

/-- Fully split scalar CSR row 138243, above 318127. -/
theorem row_138243 : ordinaryPi (FullData.A.row (138243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 318127) := ⟨Elkies28.K28Q025.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138243 : Fin 149155) 318127
    Elkies28.K28Q025.datum062.translatedRoot Elkies28.K28Q025.datum063.translatedRoot Elkies28.K28Q025.datum064.translatedRoot
    Elkies28.K28Q025.datum062.exponent Elkies28.K28Q025.datum063.exponent Elkies28.K28Q025.datum064.exponent
    Elkies28.K28Q025.datum062.root Elkies28.K28Q025.datum063.root Elkies28.K28Q025.datum064.root
    27479 27480 27481
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum062 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum062 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum063 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum063 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum064 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum064 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27481, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138243) =
      [(27479, 2), (27480, 2), (27481, 2)])

/-- Fully split scalar CSR row 138244, above 318211. -/
theorem row_138244 : ordinaryPi (FullData.A.row (138244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 318211) := ⟨Elkies28.K28Q025.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138244 : Fin 149155) 318211
    Elkies28.K28Q025.datum070.translatedRoot Elkies28.K28Q025.datum071.translatedRoot Elkies28.K28Q025.datum072.translatedRoot
    Elkies28.K28Q025.datum070.exponent Elkies28.K28Q025.datum071.exponent Elkies28.K28Q025.datum072.exponent
    Elkies28.K28Q025.datum070.root Elkies28.K28Q025.datum071.root Elkies28.K28Q025.datum072.root
    27487 27488 27489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum070 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum070 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum071 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum071 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum072 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum072 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138244) =
      [(27487, 2), (27488, 2), (27489, 2)])

/-- Fully split scalar CSR row 138245, above 318271. -/
theorem row_138245 : ordinaryPi (FullData.A.row (138245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 318271) := ⟨Elkies28.K28Q025.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138245 : Fin 149155) 318271
    Elkies28.K28Q025.datum075.translatedRoot Elkies28.K28Q025.datum076.translatedRoot Elkies28.K28Q025.datum077.translatedRoot
    Elkies28.K28Q025.datum075.exponent Elkies28.K28Q025.datum076.exponent Elkies28.K28Q025.datum077.exponent
    Elkies28.K28Q025.datum075.root Elkies28.K28Q025.datum076.root Elkies28.K28Q025.datum077.root
    27492 27493 27494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum075 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum075 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum076 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum076 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum077 ∈ Elkies28.K28C137.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum077 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨27494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138245) =
      [(27492, 2), (27493, 2), (27494, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
