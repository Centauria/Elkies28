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
/-- Fully split scalar CSR row 139946, above 451181. -/
theorem row_139946 : ordinaryPi (FullData.A.row (139946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451181) := ⟨Elkies28.K28Q050.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139946 : Fin 149155) 451181
    Elkies28.K28Q050.datum314.translatedRoot Elkies28.K28Q050.datum315.translatedRoot Elkies28.K28Q050.datum316.translatedRoot
    Elkies28.K28Q050.datum314.exponent Elkies28.K28Q050.datum315.exponent Elkies28.K28Q050.datum316.exponent
    Elkies28.K28Q050.datum314.root Elkies28.K28Q050.datum315.root Elkies28.K28Q050.datum316.root
    37731 37732 37733
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum314 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum314 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum315 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum315 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum316 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum316 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37733, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139946) =
      [(37731, 2), (37732, 2), (37733, 2)])

/-- Fully split scalar CSR row 139947, above 451709. -/
theorem row_139947 : ordinaryPi (FullData.A.row (139947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451709) := ⟨Elkies28.K28Q050.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139947 : Fin 149155) 451709
    Elkies28.K28Q050.datum336.translatedRoot Elkies28.K28Q050.datum337.translatedRoot Elkies28.K28Q050.datum338.translatedRoot
    Elkies28.K28Q050.datum336.exponent Elkies28.K28Q050.datum337.exponent Elkies28.K28Q050.datum338.exponent
    Elkies28.K28Q050.datum336.root Elkies28.K28Q050.datum337.root Elkies28.K28Q050.datum338.root
    37753 37754 37755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum336 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum336 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum337 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum337 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum338 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum338 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139947) =
      [(37753, 2), (37754, 2), (37755, 2)])

/-- Fully split scalar CSR row 139948, above 451753. -/
theorem row_139948 : ordinaryPi (FullData.A.row (139948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451753) := ⟨Elkies28.K28Q050.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139948 : Fin 149155) 451753
    Elkies28.K28Q050.datum341.translatedRoot Elkies28.K28Q050.datum342.translatedRoot Elkies28.K28Q050.datum343.translatedRoot
    Elkies28.K28Q050.datum341.exponent Elkies28.K28Q050.datum342.exponent Elkies28.K28Q050.datum343.exponent
    Elkies28.K28Q050.datum341.root Elkies28.K28Q050.datum342.root Elkies28.K28Q050.datum343.root
    37758 37759 37760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum341 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum341 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum342 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum342 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum343 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum343 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139948) =
      [(37758, 2), (37759, 2), (37760, 2)])

/-- Fully split scalar CSR row 139949, above 451771. -/
theorem row_139949 : ordinaryPi (FullData.A.row (139949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451771) := ⟨Elkies28.K28Q050.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139949 : Fin 149155) 451771
    Elkies28.K28Q050.datum344.translatedRoot Elkies28.K28Q050.datum345.translatedRoot Elkies28.K28Q050.datum346.translatedRoot
    Elkies28.K28Q050.datum344.exponent Elkies28.K28Q050.datum345.exponent Elkies28.K28Q050.datum346.exponent
    Elkies28.K28Q050.datum344.root Elkies28.K28Q050.datum345.root Elkies28.K28Q050.datum346.root
    37761 37762 37763
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum344 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum344 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum345 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum345 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum346 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum346 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37763, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139949) =
      [(37761, 2), (37762, 2), (37763, 2)])

/-- Fully split scalar CSR row 139950, above 451783. -/
theorem row_139950 : ordinaryPi (FullData.A.row (139950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451783) := ⟨Elkies28.K28Q050.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139950 : Fin 149155) 451783
    Elkies28.K28Q050.datum347.translatedRoot Elkies28.K28Q050.datum348.translatedRoot Elkies28.K28Q050.datum349.translatedRoot
    Elkies28.K28Q050.datum347.exponent Elkies28.K28Q050.datum348.exponent Elkies28.K28Q050.datum349.exponent
    Elkies28.K28Q050.datum347.root Elkies28.K28Q050.datum348.root Elkies28.K28Q050.datum349.root
    37764 37765 37766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum347 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum347 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum348 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum348 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum349 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum349 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139950) =
      [(37764, 2), (37765, 2), (37766, 2)])

/-- Fully split scalar CSR row 139951, above 451793. -/
theorem row_139951 : ordinaryPi (FullData.A.row (139951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451793) := ⟨Elkies28.K28Q050.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139951 : Fin 149155) 451793
    Elkies28.K28Q050.datum350.translatedRoot Elkies28.K28Q050.datum351.translatedRoot Elkies28.K28Q050.datum352.translatedRoot
    Elkies28.K28Q050.datum350.exponent Elkies28.K28Q050.datum351.exponent Elkies28.K28Q050.datum352.exponent
    Elkies28.K28Q050.datum350.root Elkies28.K28Q050.datum351.root Elkies28.K28Q050.datum352.root
    37767 37768 37769
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum350 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum350 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum351 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum351 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum352 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum352 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37769, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139951) =
      [(37767, 2), (37768, 2), (37769, 2)])

/-- Fully split scalar CSR row 139952, above 451903. -/
theorem row_139952 : ordinaryPi (FullData.A.row (139952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451903) := ⟨Elkies28.K28Q050.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139952 : Fin 149155) 451903
    Elkies28.K28Q050.datum359.translatedRoot Elkies28.K28Q050.datum360.translatedRoot Elkies28.K28Q050.datum361.translatedRoot
    Elkies28.K28Q050.datum359.exponent Elkies28.K28Q050.datum360.exponent Elkies28.K28Q050.datum361.exponent
    Elkies28.K28Q050.datum359.root Elkies28.K28Q050.datum360.root Elkies28.K28Q050.datum361.root
    37776 37777 37778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum359 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum359 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum360 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum360 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum361 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum361 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139952) =
      [(37776, 2), (37777, 2), (37778, 2)])

/-- Fully split scalar CSR row 139953, above 451933. -/
theorem row_139953 : ordinaryPi (FullData.A.row (139953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451933) := ⟨Elkies28.K28Q050.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139953 : Fin 149155) 451933
    Elkies28.K28Q050.datum364.translatedRoot Elkies28.K28Q050.datum365.translatedRoot Elkies28.K28Q050.datum366.translatedRoot
    Elkies28.K28Q050.datum364.exponent Elkies28.K28Q050.datum365.exponent Elkies28.K28Q050.datum366.exponent
    Elkies28.K28Q050.datum364.root Elkies28.K28Q050.datum365.root Elkies28.K28Q050.datum366.root
    37781 37782 37783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum364 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum364 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum365 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum365 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum366 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum366 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139953) =
      [(37781, 2), (37782, 2), (37783, 2)])

/-- Fully split scalar CSR row 139954, above 451961. -/
theorem row_139954 : ordinaryPi (FullData.A.row (139954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451961) := ⟨Elkies28.K28Q050.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139954 : Fin 149155) 451961
    Elkies28.K28Q050.datum368.translatedRoot Elkies28.K28Q050.datum369.translatedRoot Elkies28.K28Q050.datum370.translatedRoot
    Elkies28.K28Q050.datum368.exponent Elkies28.K28Q050.datum369.exponent Elkies28.K28Q050.datum370.exponent
    Elkies28.K28Q050.datum368.root Elkies28.K28Q050.datum369.root Elkies28.K28Q050.datum370.root
    37785 37786 37787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum368 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum368 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum369 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum369 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum369 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum370 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum370 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139954) =
      [(37785, 2), (37786, 2), (37787, 2)])

/-- Fully split scalar CSR row 139955, above 451967. -/
theorem row_139955 : ordinaryPi (FullData.A.row (139955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451967) := ⟨Elkies28.K28Q050.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139955 : Fin 149155) 451967
    Elkies28.K28Q050.datum371.translatedRoot Elkies28.K28Q050.datum372.translatedRoot Elkies28.K28Q050.datum373.translatedRoot
    Elkies28.K28Q050.datum371.exponent Elkies28.K28Q050.datum372.exponent Elkies28.K28Q050.datum373.exponent
    Elkies28.K28Q050.datum371.root Elkies28.K28Q050.datum372.root Elkies28.K28Q050.datum373.root
    37788 37789 37790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum371 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum371 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum372 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum372 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum373 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum373 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139955) =
      [(37788, 2), (37789, 2), (37790, 2)])

/-- Fully split scalar CSR row 139956, above 451987. -/
theorem row_139956 : ordinaryPi (FullData.A.row (139956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451987) := ⟨Elkies28.K28Q050.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139956 : Fin 149155) 451987
    Elkies28.K28Q050.datum374.translatedRoot Elkies28.K28Q050.datum375.translatedRoot Elkies28.K28Q050.datum376.translatedRoot
    Elkies28.K28Q050.datum374.exponent Elkies28.K28Q050.datum375.exponent Elkies28.K28Q050.datum376.exponent
    Elkies28.K28Q050.datum374.root Elkies28.K28Q050.datum375.root Elkies28.K28Q050.datum376.root
    37791 37792 37793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum374 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum374 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum375 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum375 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum376 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum376 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139956) =
      [(37791, 2), (37792, 2), (37793, 2)])

/-- Fully split scalar CSR row 139957, above 452033. -/
theorem row_139957 : ordinaryPi (FullData.A.row (139957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 452033) := ⟨Elkies28.K28Q050.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139957 : Fin 149155) 452033
    Elkies28.K28Q050.datum378.translatedRoot Elkies28.K28Q050.datum379.translatedRoot Elkies28.K28Q050.datum380.translatedRoot
    Elkies28.K28Q050.datum378.exponent Elkies28.K28Q050.datum379.exponent Elkies28.K28Q050.datum380.exponent
    Elkies28.K28Q050.datum378.root Elkies28.K28Q050.datum379.root Elkies28.K28Q050.datum380.root
    37795 37796 37797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum378 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum378 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum379 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum379 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum380 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum380 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139957) =
      [(37795, 2), (37796, 2), (37797, 2)])

/-- Fully split scalar CSR row 139958, above 452041. -/
theorem row_139958 : ordinaryPi (FullData.A.row (139958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 452041) := ⟨Elkies28.K28Q050.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139958 : Fin 149155) 452041
    Elkies28.K28Q050.datum381.translatedRoot Elkies28.K28Q050.datum382.translatedRoot Elkies28.K28Q050.datum383.translatedRoot
    Elkies28.K28Q050.datum381.exponent Elkies28.K28Q050.datum382.exponent Elkies28.K28Q050.datum383.exponent
    Elkies28.K28Q050.datum381.root Elkies28.K28Q050.datum382.root Elkies28.K28Q050.datum383.root
    37798 37799 37800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum381 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum381 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum382 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum382 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum383 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum383 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139958) =
      [(37798, 2), (37799, 2), (37800, 2)])

/-- Fully split scalar CSR row 139959, above 452297. -/
theorem row_139959 : ordinaryPi (FullData.A.row (139959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 452297) := ⟨Elkies28.K28Q050.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139959 : Fin 149155) 452297
    Elkies28.K28Q050.datum397.translatedRoot Elkies28.K28Q050.datum398.translatedRoot Elkies28.K28Q050.datum399.translatedRoot
    Elkies28.K28Q050.datum397.exponent Elkies28.K28Q050.datum398.exponent Elkies28.K28Q050.datum399.exponent
    Elkies28.K28Q050.datum397.root Elkies28.K28Q050.datum398.root Elkies28.K28Q050.datum399.root
    37814 37815 37816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum397 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum397 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum398 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum398 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum399 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum399 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139959) =
      [(37814, 2), (37815, 2), (37816, 2)])

/-- Fully split scalar CSR row 139960, above 452329. -/
theorem row_139960 : ordinaryPi (FullData.A.row (139960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 452329) := ⟨Elkies28.K28Q051.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139960 : Fin 149155) 452329
    Elkies28.K28Q051.datum000.translatedRoot Elkies28.K28Q051.datum001.translatedRoot Elkies28.K28Q051.datum002.translatedRoot
    Elkies28.K28Q051.datum000.exponent Elkies28.K28Q051.datum001.exponent Elkies28.K28Q051.datum002.exponent
    Elkies28.K28Q051.datum000.root Elkies28.K28Q051.datum001.root Elkies28.K28Q051.datum002.root
    37817 37818 37819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum000 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum000 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum001 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum001 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum002 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum002 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139960) =
      [(37817, 2), (37818, 2), (37819, 2)])

/-- Fully split scalar CSR row 139961, above 452579. -/
theorem row_139961 : ordinaryPi (FullData.A.row (139961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 452579) := ⟨Elkies28.K28Q051.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139961 : Fin 149155) 452579
    Elkies28.K28Q051.datum009.translatedRoot Elkies28.K28Q051.datum010.translatedRoot Elkies28.K28Q051.datum011.translatedRoot
    Elkies28.K28Q051.datum009.exponent Elkies28.K28Q051.datum010.exponent Elkies28.K28Q051.datum011.exponent
    Elkies28.K28Q051.datum009.root Elkies28.K28Q051.datum010.root Elkies28.K28Q051.datum011.root
    37826 37827 37828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum009 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum009 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum010 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum010 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum011 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum011 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139961) =
      [(37826, 2), (37827, 2), (37828, 2)])

/-- Fully split scalar CSR row 139962, above 452597. -/
theorem row_139962 : ordinaryPi (FullData.A.row (139962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 452597) := ⟨Elkies28.K28Q051.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139962 : Fin 149155) 452597
    Elkies28.K28Q051.datum013.translatedRoot Elkies28.K28Q051.datum014.translatedRoot Elkies28.K28Q051.datum015.translatedRoot
    Elkies28.K28Q051.datum013.exponent Elkies28.K28Q051.datum014.exponent Elkies28.K28Q051.datum015.exponent
    Elkies28.K28Q051.datum013.root Elkies28.K28Q051.datum014.root Elkies28.K28Q051.datum015.root
    37830 37831 37832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum013 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum013 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum014 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum014 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum015 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum015 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139962) =
      [(37830, 2), (37831, 2), (37832, 2)])

/-- Fully split scalar CSR row 139963, above 452687. -/
theorem row_139963 : ordinaryPi (FullData.A.row (139963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 452687) := ⟨Elkies28.K28Q051.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139963 : Fin 149155) 452687
    Elkies28.K28Q051.datum018.translatedRoot Elkies28.K28Q051.datum019.translatedRoot Elkies28.K28Q051.datum020.translatedRoot
    Elkies28.K28Q051.datum018.exponent Elkies28.K28Q051.datum019.exponent Elkies28.K28Q051.datum020.exponent
    Elkies28.K28Q051.datum018.root Elkies28.K28Q051.datum019.root Elkies28.K28Q051.datum020.root
    37835 37836 37837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum018 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum018 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum019 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum019 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum020 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum020 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139963) =
      [(37835, 2), (37836, 2), (37837, 2)])

/-- Fully split scalar CSR row 139964, above 452689. -/
theorem row_139964 : ordinaryPi (FullData.A.row (139964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 452689) := ⟨Elkies28.K28Q051.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139964 : Fin 149155) 452689
    Elkies28.K28Q051.datum021.translatedRoot Elkies28.K28Q051.datum022.translatedRoot Elkies28.K28Q051.datum023.translatedRoot
    Elkies28.K28Q051.datum021.exponent Elkies28.K28Q051.datum022.exponent Elkies28.K28Q051.datum023.exponent
    Elkies28.K28Q051.datum021.root Elkies28.K28Q051.datum022.root Elkies28.K28Q051.datum023.root
    37838 37839 37840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum021 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum021 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum022 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum022 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum023 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum023 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139964) =
      [(37838, 2), (37839, 2), (37840, 2)])

/-- Fully split scalar CSR row 139965, above 452731. -/
theorem row_139965 : ordinaryPi (FullData.A.row (139965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 452731) := ⟨Elkies28.K28Q051.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139965 : Fin 149155) 452731
    Elkies28.K28Q051.datum025.translatedRoot Elkies28.K28Q051.datum026.translatedRoot Elkies28.K28Q051.datum027.translatedRoot
    Elkies28.K28Q051.datum025.exponent Elkies28.K28Q051.datum026.exponent Elkies28.K28Q051.datum027.exponent
    Elkies28.K28Q051.datum025.root Elkies28.K28Q051.datum026.root Elkies28.K28Q051.datum027.root
    37842 37843 37844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum025 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum025 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum026 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum026 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum027 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum027 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum027 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139965) =
      [(37842, 2), (37843, 2), (37844, 2)])

/-- Fully split scalar CSR row 139966, above 452873. -/
theorem row_139966 : ordinaryPi (FullData.A.row (139966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 452873) := ⟨Elkies28.K28Q051.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139966 : Fin 149155) 452873
    Elkies28.K28Q051.datum032.translatedRoot Elkies28.K28Q051.datum033.translatedRoot Elkies28.K28Q051.datum034.translatedRoot
    Elkies28.K28Q051.datum032.exponent Elkies28.K28Q051.datum033.exponent Elkies28.K28Q051.datum034.exponent
    Elkies28.K28Q051.datum032.root Elkies28.K28Q051.datum033.root Elkies28.K28Q051.datum034.root
    37849 37850 37851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum032 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum032 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum033 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum033 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum033 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum034 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum034 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum034 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139966) =
      [(37849, 2), (37850, 2), (37851, 2)])

/-- Fully split scalar CSR row 139967, above 453119. -/
theorem row_139967 : ordinaryPi (FullData.A.row (139967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453119) := ⟨Elkies28.K28Q051.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139967 : Fin 149155) 453119
    Elkies28.K28Q051.datum043.translatedRoot Elkies28.K28Q051.datum044.translatedRoot Elkies28.K28Q051.datum045.translatedRoot
    Elkies28.K28Q051.datum043.exponent Elkies28.K28Q051.datum044.exponent Elkies28.K28Q051.datum045.exponent
    Elkies28.K28Q051.datum043.root Elkies28.K28Q051.datum044.root Elkies28.K28Q051.datum045.root
    37860 37861 37862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum043 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum043 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum044 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum044 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum045 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum045 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum045 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139967) =
      [(37860, 2), (37861, 2), (37862, 2)])

/-- Fully split scalar CSR row 139968, above 453143. -/
theorem row_139968 : ordinaryPi (FullData.A.row (139968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453143) := ⟨Elkies28.K28Q051.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139968 : Fin 149155) 453143
    Elkies28.K28Q051.datum048.translatedRoot Elkies28.K28Q051.datum049.translatedRoot Elkies28.K28Q051.datum050.translatedRoot
    Elkies28.K28Q051.datum048.exponent Elkies28.K28Q051.datum049.exponent Elkies28.K28Q051.datum050.exponent
    Elkies28.K28Q051.datum048.root Elkies28.K28Q051.datum049.root Elkies28.K28Q051.datum050.root
    37865 37866 37867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum048 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum048 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum049 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum049 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum049 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum050 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum050 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139968) =
      [(37865, 2), (37866, 2), (37867, 2)])

/-- Fully split scalar CSR row 139969, above 453157. -/
theorem row_139969 : ordinaryPi (FullData.A.row (139969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453157) := ⟨Elkies28.K28Q051.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139969 : Fin 149155) 453157
    Elkies28.K28Q051.datum051.translatedRoot Elkies28.K28Q051.datum052.translatedRoot Elkies28.K28Q051.datum053.translatedRoot
    Elkies28.K28Q051.datum051.exponent Elkies28.K28Q051.datum052.exponent Elkies28.K28Q051.datum053.exponent
    Elkies28.K28Q051.datum051.root Elkies28.K28Q051.datum052.root Elkies28.K28Q051.datum053.root
    37868 37869 37870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum051 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum051 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum052 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum052 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum053 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum053 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139969) =
      [(37868, 2), (37869, 2), (37870, 2)])

/-- Fully split scalar CSR row 139970, above 453199. -/
theorem row_139970 : ordinaryPi (FullData.A.row (139970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453199) := ⟨Elkies28.K28Q051.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139970 : Fin 149155) 453199
    Elkies28.K28Q051.datum056.translatedRoot Elkies28.K28Q051.datum057.translatedRoot Elkies28.K28Q051.datum058.translatedRoot
    Elkies28.K28Q051.datum056.exponent Elkies28.K28Q051.datum057.exponent Elkies28.K28Q051.datum058.exponent
    Elkies28.K28Q051.datum056.root Elkies28.K28Q051.datum057.root Elkies28.K28Q051.datum058.root
    37873 37874 37875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum056 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum056 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum057 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum057 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum058 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum058 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139970) =
      [(37873, 2), (37874, 2), (37875, 2)])

/-- Fully split scalar CSR row 139971, above 453239. -/
theorem row_139971 : ordinaryPi (FullData.A.row (139971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453239) := ⟨Elkies28.K28Q051.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139971 : Fin 149155) 453239
    Elkies28.K28Q051.datum062.translatedRoot Elkies28.K28Q051.datum063.translatedRoot Elkies28.K28Q051.datum064.translatedRoot
    Elkies28.K28Q051.datum062.exponent Elkies28.K28Q051.datum063.exponent Elkies28.K28Q051.datum064.exponent
    Elkies28.K28Q051.datum062.root Elkies28.K28Q051.datum063.root Elkies28.K28Q051.datum064.root
    37879 37880 37881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum062 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum062 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum063 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum063 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum064 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum064 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139971) =
      [(37879, 2), (37880, 2), (37881, 2)])

/-- Fully split scalar CSR row 139972, above 453311. -/
theorem row_139972 : ordinaryPi (FullData.A.row (139972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453311) := ⟨Elkies28.K28Q051.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139972 : Fin 149155) 453311
    Elkies28.K28Q051.datum067.translatedRoot Elkies28.K28Q051.datum068.translatedRoot Elkies28.K28Q051.datum069.translatedRoot
    Elkies28.K28Q051.datum067.exponent Elkies28.K28Q051.datum068.exponent Elkies28.K28Q051.datum069.exponent
    Elkies28.K28Q051.datum067.root Elkies28.K28Q051.datum068.root Elkies28.K28Q051.datum069.root
    37884 37885 37886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum067 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum067 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum068 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum068 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum069 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum069 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139972) =
      [(37884, 2), (37885, 2), (37886, 2)])

/-- Fully split scalar CSR row 139973, above 453329. -/
theorem row_139973 : ordinaryPi (FullData.A.row (139973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453329) := ⟨Elkies28.K28Q051.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139973 : Fin 149155) 453329
    Elkies28.K28Q051.datum070.translatedRoot Elkies28.K28Q051.datum071.translatedRoot Elkies28.K28Q051.datum072.translatedRoot
    Elkies28.K28Q051.datum070.exponent Elkies28.K28Q051.datum071.exponent Elkies28.K28Q051.datum072.exponent
    Elkies28.K28Q051.datum070.root Elkies28.K28Q051.datum071.root Elkies28.K28Q051.datum072.root
    37887 37888 37889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum070 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum070 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum071 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum071 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum072 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum072 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139973) =
      [(37887, 2), (37888, 2), (37889, 2)])

/-- Fully split scalar CSR row 139974, above 453527. -/
theorem row_139974 : ordinaryPi (FullData.A.row (139974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453527) := ⟨Elkies28.K28Q051.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139974 : Fin 149155) 453527
    Elkies28.K28Q051.datum078.translatedRoot Elkies28.K28Q051.datum079.translatedRoot Elkies28.K28Q051.datum080.translatedRoot
    Elkies28.K28Q051.datum078.exponent Elkies28.K28Q051.datum079.exponent Elkies28.K28Q051.datum080.exponent
    Elkies28.K28Q051.datum078.root Elkies28.K28Q051.datum079.root Elkies28.K28Q051.datum080.root
    37895 37896 37897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum078 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum078 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum079 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum079 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum080 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum080 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139974) =
      [(37895, 2), (37896, 2), (37897, 2)])

/-- Fully split scalar CSR row 139975, above 453553. -/
theorem row_139975 : ordinaryPi (FullData.A.row (139975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453553) := ⟨Elkies28.K28Q051.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139975 : Fin 149155) 453553
    Elkies28.K28Q051.datum081.translatedRoot Elkies28.K28Q051.datum082.translatedRoot Elkies28.K28Q051.datum083.translatedRoot
    Elkies28.K28Q051.datum081.exponent Elkies28.K28Q051.datum082.exponent Elkies28.K28Q051.datum083.exponent
    Elkies28.K28Q051.datum081.root Elkies28.K28Q051.datum082.root Elkies28.K28Q051.datum083.root
    37898 37899 37900
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum081 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum081 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum082 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum082 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum082 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum083 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum083 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37900, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139975) =
      [(37898, 2), (37899, 2), (37900, 2)])

/-- Fully split scalar CSR row 139976, above 453641. -/
theorem row_139976 : ordinaryPi (FullData.A.row (139976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453641) := ⟨Elkies28.K28Q051.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139976 : Fin 149155) 453641
    Elkies28.K28Q051.datum089.translatedRoot Elkies28.K28Q051.datum090.translatedRoot Elkies28.K28Q051.datum091.translatedRoot
    Elkies28.K28Q051.datum089.exponent Elkies28.K28Q051.datum090.exponent Elkies28.K28Q051.datum091.exponent
    Elkies28.K28Q051.datum089.root Elkies28.K28Q051.datum090.root Elkies28.K28Q051.datum091.root
    37906 37907 37908
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum089 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum089 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum090 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum090 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum091 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum091 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37908, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139976) =
      [(37906, 2), (37907, 2), (37908, 2)])

/-- Fully split scalar CSR row 139977, above 453707. -/
theorem row_139977 : ordinaryPi (FullData.A.row (139977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453707) := ⟨Elkies28.K28Q051.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139977 : Fin 149155) 453707
    Elkies28.K28Q051.datum095.translatedRoot Elkies28.K28Q051.datum096.translatedRoot Elkies28.K28Q051.datum097.translatedRoot
    Elkies28.K28Q051.datum095.exponent Elkies28.K28Q051.datum096.exponent Elkies28.K28Q051.datum097.exponent
    Elkies28.K28Q051.datum095.root Elkies28.K28Q051.datum096.root Elkies28.K28Q051.datum097.root
    37912 37913 37914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum095 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum095 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum096 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum096 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum097 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum097 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139977) =
      [(37912, 2), (37913, 2), (37914, 2)])

/-- Fully split scalar CSR row 139978, above 453799. -/
theorem row_139978 : ordinaryPi (FullData.A.row (139978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453799) := ⟨Elkies28.K28Q051.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139978 : Fin 149155) 453799
    Elkies28.K28Q051.datum101.translatedRoot Elkies28.K28Q051.datum102.translatedRoot Elkies28.K28Q051.datum103.translatedRoot
    Elkies28.K28Q051.datum101.exponent Elkies28.K28Q051.datum102.exponent Elkies28.K28Q051.datum103.exponent
    Elkies28.K28Q051.datum101.root Elkies28.K28Q051.datum102.root Elkies28.K28Q051.datum103.root
    37918 37919 37920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum101 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum101 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum102 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum102 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum103 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum103 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139978) =
      [(37918, 2), (37919, 2), (37920, 2)])

/-- Fully split scalar CSR row 139979, above 453851. -/
theorem row_139979 : ordinaryPi (FullData.A.row (139979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453851) := ⟨Elkies28.K28Q051.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139979 : Fin 149155) 453851
    Elkies28.K28Q051.datum106.translatedRoot Elkies28.K28Q051.datum107.translatedRoot Elkies28.K28Q051.datum108.translatedRoot
    Elkies28.K28Q051.datum106.exponent Elkies28.K28Q051.datum107.exponent Elkies28.K28Q051.datum108.exponent
    Elkies28.K28Q051.datum106.root Elkies28.K28Q051.datum107.root Elkies28.K28Q051.datum108.root
    37923 37924 37925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum106 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum106 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum107 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum107 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum108 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum108 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139979) =
      [(37923, 2), (37924, 2), (37925, 2)])

/-- Fully split scalar CSR row 139980, above 453913. -/
theorem row_139980 : ordinaryPi (FullData.A.row (139980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453913) := ⟨Elkies28.K28Q051.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139980 : Fin 149155) 453913
    Elkies28.K28Q051.datum111.translatedRoot Elkies28.K28Q051.datum112.translatedRoot Elkies28.K28Q051.datum113.translatedRoot
    Elkies28.K28Q051.datum111.exponent Elkies28.K28Q051.datum112.exponent Elkies28.K28Q051.datum113.exponent
    Elkies28.K28Q051.datum111.root Elkies28.K28Q051.datum112.root Elkies28.K28Q051.datum113.root
    37928 37929 37930
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum111 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum111 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum112 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum112 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum113 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum113 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37930, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139980) =
      [(37928, 2), (37929, 2), (37930, 2)])

/-- Fully split scalar CSR row 139981, above 453977. -/
theorem row_139981 : ordinaryPi (FullData.A.row (139981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453977) := ⟨Elkies28.K28Q051.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139981 : Fin 149155) 453977
    Elkies28.K28Q051.datum117.translatedRoot Elkies28.K28Q051.datum118.translatedRoot Elkies28.K28Q051.datum119.translatedRoot
    Elkies28.K28Q051.datum117.exponent Elkies28.K28Q051.datum118.exponent Elkies28.K28Q051.datum119.exponent
    Elkies28.K28Q051.datum117.root Elkies28.K28Q051.datum118.root Elkies28.K28Q051.datum119.root
    37934 37935 37936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum117 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum117 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum117 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum118 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum118 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum118 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum119 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum119 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum119 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139981) =
      [(37934, 2), (37935, 2), (37936, 2)])

/-- Fully split scalar CSR row 139982, above 453983. -/
theorem row_139982 : ordinaryPi (FullData.A.row (139982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 453983) := ⟨Elkies28.K28Q051.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139982 : Fin 149155) 453983
    Elkies28.K28Q051.datum120.translatedRoot Elkies28.K28Q051.datum121.translatedRoot Elkies28.K28Q051.datum122.translatedRoot
    Elkies28.K28Q051.datum120.exponent Elkies28.K28Q051.datum121.exponent Elkies28.K28Q051.datum122.exponent
    Elkies28.K28Q051.datum120.root Elkies28.K28Q051.datum121.root Elkies28.K28Q051.datum122.root
    37937 37938 37939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum120 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum120 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum121 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum121 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum122 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum122 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139982) =
      [(37937, 2), (37938, 2), (37939, 2)])

/-- Fully split scalar CSR row 139983, above 454039. -/
theorem row_139983 : ordinaryPi (FullData.A.row (139983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 454039) := ⟨Elkies28.K28Q051.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139983 : Fin 149155) 454039
    Elkies28.K28Q051.datum127.translatedRoot Elkies28.K28Q051.datum128.translatedRoot Elkies28.K28Q051.datum129.translatedRoot
    Elkies28.K28Q051.datum127.exponent Elkies28.K28Q051.datum128.exponent Elkies28.K28Q051.datum129.exponent
    Elkies28.K28Q051.datum127.root Elkies28.K28Q051.datum128.root Elkies28.K28Q051.datum129.root
    37944 37945 37946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum127 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum127 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum128 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum128 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum129 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum129 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139983) =
      [(37944, 2), (37945, 2), (37946, 2)])

/-- Fully split scalar CSR row 139984, above 454061. -/
theorem row_139984 : ordinaryPi (FullData.A.row (139984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 454061) := ⟨Elkies28.K28Q051.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139984 : Fin 149155) 454061
    Elkies28.K28Q051.datum130.translatedRoot Elkies28.K28Q051.datum131.translatedRoot Elkies28.K28Q051.datum132.translatedRoot
    Elkies28.K28Q051.datum130.exponent Elkies28.K28Q051.datum131.exponent Elkies28.K28Q051.datum132.exponent
    Elkies28.K28Q051.datum130.root Elkies28.K28Q051.datum131.root Elkies28.K28Q051.datum132.root
    37947 37948 37949
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum130 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum130 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum130 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum131 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum131 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum132 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum132 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum132 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37949, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139984) =
      [(37947, 2), (37948, 2), (37949, 2)])

/-- Fully split scalar CSR row 139985, above 454141. -/
theorem row_139985 : ordinaryPi (FullData.A.row (139985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 454141) := ⟨Elkies28.K28Q051.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139985 : Fin 149155) 454141
    Elkies28.K28Q051.datum136.translatedRoot Elkies28.K28Q051.datum137.translatedRoot Elkies28.K28Q051.datum138.translatedRoot
    Elkies28.K28Q051.datum136.exponent Elkies28.K28Q051.datum137.exponent Elkies28.K28Q051.datum138.exponent
    Elkies28.K28Q051.datum136.root Elkies28.K28Q051.datum137.root Elkies28.K28Q051.datum138.root
    37953 37954 37955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum136 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum136 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum137 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum137 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum138 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum138 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139985) =
      [(37953, 2), (37954, 2), (37955, 2)])

/-- Fully split scalar CSR row 139986, above 454229. -/
theorem row_139986 : ordinaryPi (FullData.A.row (139986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 454229) := ⟨Elkies28.K28Q051.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139986 : Fin 149155) 454229
    Elkies28.K28Q051.datum141.translatedRoot Elkies28.K28Q051.datum142.translatedRoot Elkies28.K28Q051.datum143.translatedRoot
    Elkies28.K28Q051.datum141.exponent Elkies28.K28Q051.datum142.exponent Elkies28.K28Q051.datum143.exponent
    Elkies28.K28Q051.datum141.root Elkies28.K28Q051.datum142.root Elkies28.K28Q051.datum143.root
    37958 37959 37960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum141 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum141 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum142 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum142 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum143 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum143 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum143 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139986) =
      [(37958, 2), (37959, 2), (37960, 2)])

/-- Fully split scalar CSR row 139987, above 454379. -/
theorem row_139987 : ordinaryPi (FullData.A.row (139987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 454379) := ⟨Elkies28.K28Q051.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139987 : Fin 149155) 454379
    Elkies28.K28Q051.datum151.translatedRoot Elkies28.K28Q051.datum152.translatedRoot Elkies28.K28Q051.datum153.translatedRoot
    Elkies28.K28Q051.datum151.exponent Elkies28.K28Q051.datum152.exponent Elkies28.K28Q051.datum153.exponent
    Elkies28.K28Q051.datum151.root Elkies28.K28Q051.datum152.root Elkies28.K28Q051.datum153.root
    37968 37969 37970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum151 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum151 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum152 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum152 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum153 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum153 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139987) =
      [(37968, 2), (37969, 2), (37970, 2)])

/-- Fully split scalar CSR row 139988, above 454507. -/
theorem row_139988 : ordinaryPi (FullData.A.row (139988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 454507) := ⟨Elkies28.K28Q051.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139988 : Fin 149155) 454507
    Elkies28.K28Q051.datum157.translatedRoot Elkies28.K28Q051.datum158.translatedRoot Elkies28.K28Q051.datum159.translatedRoot
    Elkies28.K28Q051.datum157.exponent Elkies28.K28Q051.datum158.exponent Elkies28.K28Q051.datum159.exponent
    Elkies28.K28Q051.datum157.root Elkies28.K28Q051.datum158.root Elkies28.K28Q051.datum159.root
    37974 37975 37976
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum157 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum157 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum157 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum158 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum158 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum159 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum159 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37976, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139988) =
      [(37974, 2), (37975, 2), (37976, 2)])

/-- Fully split scalar CSR row 139989, above 454609. -/
theorem row_139989 : ordinaryPi (FullData.A.row (139989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 454609) := ⟨Elkies28.K28Q051.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139989 : Fin 149155) 454609
    Elkies28.K28Q051.datum164.translatedRoot Elkies28.K28Q051.datum165.translatedRoot Elkies28.K28Q051.datum166.translatedRoot
    Elkies28.K28Q051.datum164.exponent Elkies28.K28Q051.datum165.exponent Elkies28.K28Q051.datum166.exponent
    Elkies28.K28Q051.datum164.root Elkies28.K28Q051.datum165.root Elkies28.K28Q051.datum166.root
    37981 37982 37983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum164 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum164 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum165 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum165 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum166 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum166 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139989) =
      [(37981, 2), (37982, 2), (37983, 2)])

/-- Fully split scalar CSR row 139990, above 454673. -/
theorem row_139990 : ordinaryPi (FullData.A.row (139990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 454673) := ⟨Elkies28.K28Q051.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139990 : Fin 149155) 454673
    Elkies28.K28Q051.datum169.translatedRoot Elkies28.K28Q051.datum170.translatedRoot Elkies28.K28Q051.datum171.translatedRoot
    Elkies28.K28Q051.datum169.exponent Elkies28.K28Q051.datum170.exponent Elkies28.K28Q051.datum171.exponent
    Elkies28.K28Q051.datum169.root Elkies28.K28Q051.datum170.root Elkies28.K28Q051.datum171.root
    37986 37987 37988
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum169 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum169 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum170 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum170 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum170 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum171 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum171 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum171 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37988, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139990) =
      [(37986, 2), (37987, 2), (37988, 2)])

/-- Fully split scalar CSR row 139991, above 454721. -/
theorem row_139991 : ordinaryPi (FullData.A.row (139991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 454721) := ⟨Elkies28.K28Q051.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139991 : Fin 149155) 454721
    Elkies28.K28Q051.datum174.translatedRoot Elkies28.K28Q051.datum175.translatedRoot Elkies28.K28Q051.datum176.translatedRoot
    Elkies28.K28Q051.datum174.exponent Elkies28.K28Q051.datum175.exponent Elkies28.K28Q051.datum176.exponent
    Elkies28.K28Q051.datum174.root Elkies28.K28Q051.datum175.root Elkies28.K28Q051.datum176.root
    37991 37992 37993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum174 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum174 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum175 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum175 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum176 ∈ Elkies28.K28C189.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum176 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139991) =
      [(37991, 2), (37992, 2), (37993, 2)])

/-- Fully split scalar CSR row 139992, above 455003. -/
theorem row_139992 : ordinaryPi (FullData.A.row (139992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 455003) := ⟨Elkies28.K28Q051.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139992 : Fin 149155) 455003
    Elkies28.K28Q051.datum189.translatedRoot Elkies28.K28Q051.datum190.translatedRoot Elkies28.K28Q051.datum191.translatedRoot
    Elkies28.K28Q051.datum189.exponent Elkies28.K28Q051.datum190.exponent Elkies28.K28Q051.datum191.exponent
    Elkies28.K28Q051.datum189.root Elkies28.K28Q051.datum190.root Elkies28.K28Q051.datum191.root
    38006 38007 38008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum189 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum189 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum190 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum190 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum191 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum191 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139992) =
      [(38006, 2), (38007, 2), (38008, 2)])

/-- Fully split scalar CSR row 139993, above 455227. -/
theorem row_139993 : ordinaryPi (FullData.A.row (139993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 455227) := ⟨Elkies28.K28Q051.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139993 : Fin 149155) 455227
    Elkies28.K28Q051.datum203.translatedRoot Elkies28.K28Q051.datum204.translatedRoot Elkies28.K28Q051.datum205.translatedRoot
    Elkies28.K28Q051.datum203.exponent Elkies28.K28Q051.datum204.exponent Elkies28.K28Q051.datum205.exponent
    Elkies28.K28Q051.datum203.root Elkies28.K28Q051.datum204.root Elkies28.K28Q051.datum205.root
    38020 38021 38022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum203 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum203 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum204 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum204 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum205 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum205 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139993) =
      [(38020, 2), (38021, 2), (38022, 2)])

/-- Fully split scalar CSR row 139994, above 455317. -/
theorem row_139994 : ordinaryPi (FullData.A.row (139994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 455317) := ⟨Elkies28.K28Q051.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139994 : Fin 149155) 455317
    Elkies28.K28Q051.datum211.translatedRoot Elkies28.K28Q051.datum212.translatedRoot Elkies28.K28Q051.datum213.translatedRoot
    Elkies28.K28Q051.datum211.exponent Elkies28.K28Q051.datum212.exponent Elkies28.K28Q051.datum213.exponent
    Elkies28.K28Q051.datum211.root Elkies28.K28Q051.datum212.root Elkies28.K28Q051.datum213.root
    38028 38029 38030
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum211 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum211 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum212 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum212 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum213 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum213 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38030, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139994) =
      [(38028, 2), (38029, 2), (38030, 2)])

/-- Fully split scalar CSR row 139995, above 455341. -/
theorem row_139995 : ordinaryPi (FullData.A.row (139995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 455341) := ⟨Elkies28.K28Q051.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139995 : Fin 149155) 455341
    Elkies28.K28Q051.datum216.translatedRoot Elkies28.K28Q051.datum217.translatedRoot Elkies28.K28Q051.datum218.translatedRoot
    Elkies28.K28Q051.datum216.exponent Elkies28.K28Q051.datum217.exponent Elkies28.K28Q051.datum218.exponent
    Elkies28.K28Q051.datum216.root Elkies28.K28Q051.datum217.root Elkies28.K28Q051.datum218.root
    38033 38034 38035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum216 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum216 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum217 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum217 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum218 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum218 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139995) =
      [(38033, 2), (38034, 2), (38035, 2)])

/-- Fully split scalar CSR row 139996, above 455431. -/
theorem row_139996 : ordinaryPi (FullData.A.row (139996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 455431) := ⟨Elkies28.K28Q051.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139996 : Fin 149155) 455431
    Elkies28.K28Q051.datum221.translatedRoot Elkies28.K28Q051.datum222.translatedRoot Elkies28.K28Q051.datum223.translatedRoot
    Elkies28.K28Q051.datum221.exponent Elkies28.K28Q051.datum222.exponent Elkies28.K28Q051.datum223.exponent
    Elkies28.K28Q051.datum221.root Elkies28.K28Q051.datum222.root Elkies28.K28Q051.datum223.root
    38038 38039 38040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum221 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum221 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum222 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum222 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum223 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum223 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139996) =
      [(38038, 2), (38039, 2), (38040, 2)])

/-- Fully split scalar CSR row 139997, above 455513. -/
theorem row_139997 : ordinaryPi (FullData.A.row (139997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 455513) := ⟨Elkies28.K28Q051.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139997 : Fin 149155) 455513
    Elkies28.K28Q051.datum229.translatedRoot Elkies28.K28Q051.datum230.translatedRoot Elkies28.K28Q051.datum231.translatedRoot
    Elkies28.K28Q051.datum229.exponent Elkies28.K28Q051.datum230.exponent Elkies28.K28Q051.datum231.exponent
    Elkies28.K28Q051.datum229.root Elkies28.K28Q051.datum230.root Elkies28.K28Q051.datum231.root
    38046 38047 38048
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum229 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum229 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum230 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum230 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum231 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum231 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum231 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38048, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139997) =
      [(38046, 2), (38047, 2), (38048, 2)])

/-- Fully split scalar CSR row 139998, above 455579. -/
theorem row_139998 : ordinaryPi (FullData.A.row (139998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 455579) := ⟨Elkies28.K28Q051.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139998 : Fin 149155) 455579
    Elkies28.K28Q051.datum236.translatedRoot Elkies28.K28Q051.datum237.translatedRoot Elkies28.K28Q051.datum238.translatedRoot
    Elkies28.K28Q051.datum236.exponent Elkies28.K28Q051.datum237.exponent Elkies28.K28Q051.datum238.exponent
    Elkies28.K28Q051.datum236.root Elkies28.K28Q051.datum237.root Elkies28.K28Q051.datum238.root
    38053 38054 38055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum236 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum236 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum237 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum237 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum238 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum238 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum238 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139998) =
      [(38053, 2), (38054, 2), (38055, 2)])

/-- Fully split scalar CSR row 139999, above 455899. -/
theorem row_139999 : ordinaryPi (FullData.A.row (139999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 455899) := ⟨Elkies28.K28Q051.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139999 : Fin 149155) 455899
    Elkies28.K28Q051.datum249.translatedRoot Elkies28.K28Q051.datum250.translatedRoot Elkies28.K28Q051.datum251.translatedRoot
    Elkies28.K28Q051.datum249.exponent Elkies28.K28Q051.datum250.exponent Elkies28.K28Q051.datum251.exponent
    Elkies28.K28Q051.datum249.root Elkies28.K28Q051.datum250.root Elkies28.K28Q051.datum251.root
    38066 38067 38068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum249 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum249 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum250 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum250 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum251 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum251 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139999) =
      [(38066, 2), (38067, 2), (38068, 2)])

/-- Fully split scalar CSR row 140000, above 455993. -/
theorem row_140000 : ordinaryPi (FullData.A.row (140000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 455993) := ⟨Elkies28.K28Q051.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140000 : Fin 149155) 455993
    Elkies28.K28Q051.datum254.translatedRoot Elkies28.K28Q051.datum255.translatedRoot Elkies28.K28Q051.datum256.translatedRoot
    Elkies28.K28Q051.datum254.exponent Elkies28.K28Q051.datum255.exponent Elkies28.K28Q051.datum256.exponent
    Elkies28.K28Q051.datum254.root Elkies28.K28Q051.datum255.root Elkies28.K28Q051.datum256.root
    38071 38072 38073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum254 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum254 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum255 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum255 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum256 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum256 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140000) =
      [(38071, 2), (38072, 2), (38073, 2)])

/-- Fully split scalar CSR row 140001, above 456151. -/
theorem row_140001 : ordinaryPi (FullData.A.row (140001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456151) := ⟨Elkies28.K28Q051.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140001 : Fin 149155) 456151
    Elkies28.K28Q051.datum264.translatedRoot Elkies28.K28Q051.datum265.translatedRoot Elkies28.K28Q051.datum266.translatedRoot
    Elkies28.K28Q051.datum264.exponent Elkies28.K28Q051.datum265.exponent Elkies28.K28Q051.datum266.exponent
    Elkies28.K28Q051.datum264.root Elkies28.K28Q051.datum265.root Elkies28.K28Q051.datum266.root
    38081 38082 38083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum264 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum264 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum265 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum265 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum266 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum266 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140001) =
      [(38081, 2), (38082, 2), (38083, 2)])

/-- Fully split scalar CSR row 140002, above 456193. -/
theorem row_140002 : ordinaryPi (FullData.A.row (140002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456193) := ⟨Elkies28.K28Q051.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140002 : Fin 149155) 456193
    Elkies28.K28Q051.datum267.translatedRoot Elkies28.K28Q051.datum268.translatedRoot Elkies28.K28Q051.datum269.translatedRoot
    Elkies28.K28Q051.datum267.exponent Elkies28.K28Q051.datum268.exponent Elkies28.K28Q051.datum269.exponent
    Elkies28.K28Q051.datum267.root Elkies28.K28Q051.datum268.root Elkies28.K28Q051.datum269.root
    38084 38085 38086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum267 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum267 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum268 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum268 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum269 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum269 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140002) =
      [(38084, 2), (38085, 2), (38086, 2)])

/-- Fully split scalar CSR row 140003, above 456233. -/
theorem row_140003 : ordinaryPi (FullData.A.row (140003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456233) := ⟨Elkies28.K28Q051.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140003 : Fin 149155) 456233
    Elkies28.K28Q051.datum270.translatedRoot Elkies28.K28Q051.datum271.translatedRoot Elkies28.K28Q051.datum272.translatedRoot
    Elkies28.K28Q051.datum270.exponent Elkies28.K28Q051.datum271.exponent Elkies28.K28Q051.datum272.exponent
    Elkies28.K28Q051.datum270.root Elkies28.K28Q051.datum271.root Elkies28.K28Q051.datum272.root
    38087 38088 38089
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum270 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum270 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum271 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum271 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum272 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum272 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38089, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140003) =
      [(38087, 2), (38088, 2), (38089, 2)])

/-- Fully split scalar CSR row 140004, above 456241. -/
theorem row_140004 : ordinaryPi (FullData.A.row (140004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456241) := ⟨Elkies28.K28Q051.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140004 : Fin 149155) 456241
    Elkies28.K28Q051.datum273.translatedRoot Elkies28.K28Q051.datum274.translatedRoot Elkies28.K28Q051.datum275.translatedRoot
    Elkies28.K28Q051.datum273.exponent Elkies28.K28Q051.datum274.exponent Elkies28.K28Q051.datum275.exponent
    Elkies28.K28Q051.datum273.root Elkies28.K28Q051.datum274.root Elkies28.K28Q051.datum275.root
    38090 38091 38092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum273 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum273 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum274 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum274 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum275 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum275 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140004) =
      [(38090, 2), (38091, 2), (38092, 2)])

/-- Fully split scalar CSR row 140005, above 456283. -/
theorem row_140005 : ordinaryPi (FullData.A.row (140005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456283) := ⟨Elkies28.K28Q051.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140005 : Fin 149155) 456283
    Elkies28.K28Q051.datum276.translatedRoot Elkies28.K28Q051.datum277.translatedRoot Elkies28.K28Q051.datum278.translatedRoot
    Elkies28.K28Q051.datum276.exponent Elkies28.K28Q051.datum277.exponent Elkies28.K28Q051.datum278.exponent
    Elkies28.K28Q051.datum276.root Elkies28.K28Q051.datum277.root Elkies28.K28Q051.datum278.root
    38093 38094 38095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum276 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum276 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum277 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum277 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum278 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum278 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140005) =
      [(38093, 2), (38094, 2), (38095, 2)])

/-- Fully split scalar CSR row 140006, above 456409. -/
theorem row_140006 : ordinaryPi (FullData.A.row (140006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456409) := ⟨Elkies28.K28Q051.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140006 : Fin 149155) 456409
    Elkies28.K28Q051.datum284.translatedRoot Elkies28.K28Q051.datum285.translatedRoot Elkies28.K28Q051.datum286.translatedRoot
    Elkies28.K28Q051.datum284.exponent Elkies28.K28Q051.datum285.exponent Elkies28.K28Q051.datum286.exponent
    Elkies28.K28Q051.datum284.root Elkies28.K28Q051.datum285.root Elkies28.K28Q051.datum286.root
    38101 38102 38103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum284 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum284 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum285 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum285 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum286 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum286 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140006) =
      [(38101, 2), (38102, 2), (38103, 2)])

/-- Fully split scalar CSR row 140007, above 456439. -/
theorem row_140007 : ordinaryPi (FullData.A.row (140007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456439) := ⟨Elkies28.K28Q051.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140007 : Fin 149155) 456439
    Elkies28.K28Q051.datum288.translatedRoot Elkies28.K28Q051.datum289.translatedRoot Elkies28.K28Q051.datum290.translatedRoot
    Elkies28.K28Q051.datum288.exponent Elkies28.K28Q051.datum289.exponent Elkies28.K28Q051.datum290.exponent
    Elkies28.K28Q051.datum288.root Elkies28.K28Q051.datum289.root Elkies28.K28Q051.datum290.root
    38105 38106 38107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum288 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum288 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum289 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum289 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum289 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum290 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum290 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140007) =
      [(38105, 2), (38106, 2), (38107, 2)])

/-- Fully split scalar CSR row 140008, above 456461. -/
theorem row_140008 : ordinaryPi (FullData.A.row (140008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456461) := ⟨Elkies28.K28Q051.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140008 : Fin 149155) 456461
    Elkies28.K28Q051.datum291.translatedRoot Elkies28.K28Q051.datum292.translatedRoot Elkies28.K28Q051.datum293.translatedRoot
    Elkies28.K28Q051.datum291.exponent Elkies28.K28Q051.datum292.exponent Elkies28.K28Q051.datum293.exponent
    Elkies28.K28Q051.datum291.root Elkies28.K28Q051.datum292.root Elkies28.K28Q051.datum293.root
    38108 38109 38110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum291 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum291 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum292 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum292 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum293 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum293 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140008) =
      [(38108, 2), (38109, 2), (38110, 2)])

/-- Fully split scalar CSR row 140009, above 456529. -/
theorem row_140009 : ordinaryPi (FullData.A.row (140009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456529) := ⟨Elkies28.K28Q051.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140009 : Fin 149155) 456529
    Elkies28.K28Q051.datum296.translatedRoot Elkies28.K28Q051.datum297.translatedRoot Elkies28.K28Q051.datum298.translatedRoot
    Elkies28.K28Q051.datum296.exponent Elkies28.K28Q051.datum297.exponent Elkies28.K28Q051.datum298.exponent
    Elkies28.K28Q051.datum296.root Elkies28.K28Q051.datum297.root Elkies28.K28Q051.datum298.root
    38113 38114 38115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum296 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum296 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum296 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum297 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum297 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum297 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum298 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum298 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum298 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140009) =
      [(38113, 2), (38114, 2), (38115, 2)])

/-- Fully split scalar CSR row 140010, above 456553. -/
theorem row_140010 : ordinaryPi (FullData.A.row (140010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456553) := ⟨Elkies28.K28Q051.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140010 : Fin 149155) 456553
    Elkies28.K28Q051.datum299.translatedRoot Elkies28.K28Q051.datum300.translatedRoot Elkies28.K28Q051.datum301.translatedRoot
    Elkies28.K28Q051.datum299.exponent Elkies28.K28Q051.datum300.exponent Elkies28.K28Q051.datum301.exponent
    Elkies28.K28Q051.datum299.root Elkies28.K28Q051.datum300.root Elkies28.K28Q051.datum301.root
    38116 38117 38118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum299 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum299 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum300 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum300 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum301 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum301 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140010) =
      [(38116, 2), (38117, 2), (38118, 2)])

/-- Fully split scalar CSR row 140011, above 456623. -/
theorem row_140011 : ordinaryPi (FullData.A.row (140011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456623) := ⟨Elkies28.K28Q051.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140011 : Fin 149155) 456623
    Elkies28.K28Q051.datum307.translatedRoot Elkies28.K28Q051.datum308.translatedRoot Elkies28.K28Q051.datum309.translatedRoot
    Elkies28.K28Q051.datum307.exponent Elkies28.K28Q051.datum308.exponent Elkies28.K28Q051.datum309.exponent
    Elkies28.K28Q051.datum307.root Elkies28.K28Q051.datum308.root Elkies28.K28Q051.datum309.root
    38124 38125 38126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum307 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum307 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum307 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum308 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum308 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum309 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum309 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140011) =
      [(38124, 2), (38125, 2), (38126, 2)])

/-- Fully split scalar CSR row 140012, above 456763. -/
theorem row_140012 : ordinaryPi (FullData.A.row (140012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456763) := ⟨Elkies28.K28Q051.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140012 : Fin 149155) 456763
    Elkies28.K28Q051.datum315.translatedRoot Elkies28.K28Q051.datum316.translatedRoot Elkies28.K28Q051.datum317.translatedRoot
    Elkies28.K28Q051.datum315.exponent Elkies28.K28Q051.datum316.exponent Elkies28.K28Q051.datum317.exponent
    Elkies28.K28Q051.datum315.root Elkies28.K28Q051.datum316.root Elkies28.K28Q051.datum317.root
    38132 38133 38134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum315 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum315 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum316 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum316 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum317 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum317 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140012) =
      [(38132, 2), (38133, 2), (38134, 2)])

/-- Fully split scalar CSR row 140013, above 456769. -/
theorem row_140013 : ordinaryPi (FullData.A.row (140013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456769) := ⟨Elkies28.K28Q051.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140013 : Fin 149155) 456769
    Elkies28.K28Q051.datum318.translatedRoot Elkies28.K28Q051.datum319.translatedRoot Elkies28.K28Q051.datum320.translatedRoot
    Elkies28.K28Q051.datum318.exponent Elkies28.K28Q051.datum319.exponent Elkies28.K28Q051.datum320.exponent
    Elkies28.K28Q051.datum318.root Elkies28.K28Q051.datum319.root Elkies28.K28Q051.datum320.root
    38135 38136 38137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum318 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum318 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum319 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum319 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum320 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum320 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140013) =
      [(38135, 2), (38136, 2), (38137, 2)])

/-- Fully split scalar CSR row 140014, above 456991. -/
theorem row_140014 : ordinaryPi (FullData.A.row (140014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 456991) := ⟨Elkies28.K28Q051.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140014 : Fin 149155) 456991
    Elkies28.K28Q051.datum328.translatedRoot Elkies28.K28Q051.datum329.translatedRoot Elkies28.K28Q051.datum330.translatedRoot
    Elkies28.K28Q051.datum328.exponent Elkies28.K28Q051.datum329.exponent Elkies28.K28Q051.datum330.exponent
    Elkies28.K28Q051.datum328.root Elkies28.K28Q051.datum329.root Elkies28.K28Q051.datum330.root
    38145 38146 38147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum328 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum328 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum329 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum329 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum330 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum330 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140014) =
      [(38145, 2), (38146, 2), (38147, 2)])

/-- Fully split scalar CSR row 140015, above 457003. -/
theorem row_140015 : ordinaryPi (FullData.A.row (140015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457003) := ⟨Elkies28.K28Q051.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140015 : Fin 149155) 457003
    Elkies28.K28Q051.datum331.translatedRoot Elkies28.K28Q051.datum332.translatedRoot Elkies28.K28Q051.datum333.translatedRoot
    Elkies28.K28Q051.datum331.exponent Elkies28.K28Q051.datum332.exponent Elkies28.K28Q051.datum333.exponent
    Elkies28.K28Q051.datum331.root Elkies28.K28Q051.datum332.root Elkies28.K28Q051.datum333.root
    38148 38149 38150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum331 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum331 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum332 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum332 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum333 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum333 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140015) =
      [(38148, 2), (38149, 2), (38150, 2)])

/-- Fully split scalar CSR row 140016, above 457091. -/
theorem row_140016 : ordinaryPi (FullData.A.row (140016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457091) := ⟨Elkies28.K28Q051.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140016 : Fin 149155) 457091
    Elkies28.K28Q051.datum339.translatedRoot Elkies28.K28Q051.datum340.translatedRoot Elkies28.K28Q051.datum341.translatedRoot
    Elkies28.K28Q051.datum339.exponent Elkies28.K28Q051.datum340.exponent Elkies28.K28Q051.datum341.exponent
    Elkies28.K28Q051.datum339.root Elkies28.K28Q051.datum340.root Elkies28.K28Q051.datum341.root
    38156 38157 38158
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum339 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum339 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum340 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum340 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum341 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum341 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38158, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140016) =
      [(38156, 2), (38157, 2), (38158, 2)])

/-- Fully split scalar CSR row 140017, above 457151. -/
theorem row_140017 : ordinaryPi (FullData.A.row (140017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457151) := ⟨Elkies28.K28Q051.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140017 : Fin 149155) 457151
    Elkies28.K28Q051.datum345.translatedRoot Elkies28.K28Q051.datum346.translatedRoot Elkies28.K28Q051.datum347.translatedRoot
    Elkies28.K28Q051.datum345.exponent Elkies28.K28Q051.datum346.exponent Elkies28.K28Q051.datum347.exponent
    Elkies28.K28Q051.datum345.root Elkies28.K28Q051.datum346.root Elkies28.K28Q051.datum347.root
    38162 38163 38164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum345 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum345 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum346 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum346 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum347 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum347 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140017) =
      [(38162, 2), (38163, 2), (38164, 2)])

/-- Fully split scalar CSR row 140018, above 457189. -/
theorem row_140018 : ordinaryPi (FullData.A.row (140018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457189) := ⟨Elkies28.K28Q051.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140018 : Fin 149155) 457189
    Elkies28.K28Q051.datum350.translatedRoot Elkies28.K28Q051.datum351.translatedRoot Elkies28.K28Q051.datum352.translatedRoot
    Elkies28.K28Q051.datum350.exponent Elkies28.K28Q051.datum351.exponent Elkies28.K28Q051.datum352.exponent
    Elkies28.K28Q051.datum350.root Elkies28.K28Q051.datum351.root Elkies28.K28Q051.datum352.root
    38167 38168 38169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum350 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum350 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum351 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum351 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum352 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum352 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140018) =
      [(38167, 2), (38168, 2), (38169, 2)])

/-- Fully split scalar CSR row 140019, above 457229. -/
theorem row_140019 : ordinaryPi (FullData.A.row (140019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457229) := ⟨Elkies28.K28Q051.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140019 : Fin 149155) 457229
    Elkies28.K28Q051.datum354.translatedRoot Elkies28.K28Q051.datum355.translatedRoot Elkies28.K28Q051.datum356.translatedRoot
    Elkies28.K28Q051.datum354.exponent Elkies28.K28Q051.datum355.exponent Elkies28.K28Q051.datum356.exponent
    Elkies28.K28Q051.datum354.root Elkies28.K28Q051.datum355.root Elkies28.K28Q051.datum356.root
    38171 38172 38173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum354 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum354 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum355 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum355 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum356 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum356 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140019) =
      [(38171, 2), (38172, 2), (38173, 2)])

/-- Fully split scalar CSR row 140020, above 457271. -/
theorem row_140020 : ordinaryPi (FullData.A.row (140020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457271) := ⟨Elkies28.K28Q051.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140020 : Fin 149155) 457271
    Elkies28.K28Q051.datum360.translatedRoot Elkies28.K28Q051.datum361.translatedRoot Elkies28.K28Q051.datum362.translatedRoot
    Elkies28.K28Q051.datum360.exponent Elkies28.K28Q051.datum361.exponent Elkies28.K28Q051.datum362.exponent
    Elkies28.K28Q051.datum360.root Elkies28.K28Q051.datum361.root Elkies28.K28Q051.datum362.root
    38177 38178 38179
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum360 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum360 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum361 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum361 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum362 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum362 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38179, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140020) =
      [(38177, 2), (38178, 2), (38179, 2)])

/-- Fully split scalar CSR row 140021, above 457363. -/
theorem row_140021 : ordinaryPi (FullData.A.row (140021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457363) := ⟨Elkies28.K28Q051.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140021 : Fin 149155) 457363
    Elkies28.K28Q051.datum367.translatedRoot Elkies28.K28Q051.datum368.translatedRoot Elkies28.K28Q051.datum369.translatedRoot
    Elkies28.K28Q051.datum367.exponent Elkies28.K28Q051.datum368.exponent Elkies28.K28Q051.datum369.exponent
    Elkies28.K28Q051.datum367.root Elkies28.K28Q051.datum368.root Elkies28.K28Q051.datum369.root
    38184 38185 38186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum367 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum367 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum368 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum368 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum369 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum369 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum369 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140021) =
      [(38184, 2), (38185, 2), (38186, 2)])

/-- Fully split scalar CSR row 140022, above 457393. -/
theorem row_140022 : ordinaryPi (FullData.A.row (140022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457393) := ⟨Elkies28.K28Q051.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140022 : Fin 149155) 457393
    Elkies28.K28Q051.datum371.translatedRoot Elkies28.K28Q051.datum372.translatedRoot Elkies28.K28Q051.datum373.translatedRoot
    Elkies28.K28Q051.datum371.exponent Elkies28.K28Q051.datum372.exponent Elkies28.K28Q051.datum373.exponent
    Elkies28.K28Q051.datum371.root Elkies28.K28Q051.datum372.root Elkies28.K28Q051.datum373.root
    38188 38189 38190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum371 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum371 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum372 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum372 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum373 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum373 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140022) =
      [(38188, 2), (38189, 2), (38190, 2)])

/-- Fully split scalar CSR row 140023, above 457411. -/
theorem row_140023 : ordinaryPi (FullData.A.row (140023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457411) := ⟨Elkies28.K28Q051.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140023 : Fin 149155) 457411
    Elkies28.K28Q051.datum375.translatedRoot Elkies28.K28Q051.datum376.translatedRoot Elkies28.K28Q051.datum377.translatedRoot
    Elkies28.K28Q051.datum375.exponent Elkies28.K28Q051.datum376.exponent Elkies28.K28Q051.datum377.exponent
    Elkies28.K28Q051.datum375.root Elkies28.K28Q051.datum376.root Elkies28.K28Q051.datum377.root
    38192 38193 38194
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum375 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum375 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum376 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum376 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum377 ∈ Elkies28.K28C190.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum377 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38194, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140023) =
      [(38192, 2), (38193, 2), (38194, 2)])

/-- Fully split scalar CSR row 140024, above 457553. -/
theorem row_140024 : ordinaryPi (FullData.A.row (140024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457553) := ⟨Elkies28.K28Q051.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140024 : Fin 149155) 457553
    Elkies28.K28Q051.datum385.translatedRoot Elkies28.K28Q051.datum386.translatedRoot Elkies28.K28Q051.datum387.translatedRoot
    Elkies28.K28Q051.datum385.exponent Elkies28.K28Q051.datum386.exponent Elkies28.K28Q051.datum387.exponent
    Elkies28.K28Q051.datum385.root Elkies28.K28Q051.datum386.root Elkies28.K28Q051.datum387.root
    38202 38203 38204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum385 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum385 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum386 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum386 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum387 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum387 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140024) =
      [(38202, 2), (38203, 2), (38204, 2)])

/-- Fully split scalar CSR row 140025, above 457607. -/
theorem row_140025 : ordinaryPi (FullData.A.row (140025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457607) := ⟨Elkies28.K28Q051.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140025 : Fin 149155) 457607
    Elkies28.K28Q051.datum389.translatedRoot Elkies28.K28Q051.datum390.translatedRoot Elkies28.K28Q051.datum391.translatedRoot
    Elkies28.K28Q051.datum389.exponent Elkies28.K28Q051.datum390.exponent Elkies28.K28Q051.datum391.exponent
    Elkies28.K28Q051.datum389.root Elkies28.K28Q051.datum390.root Elkies28.K28Q051.datum391.root
    38206 38207 38208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum389 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum389 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum390 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum390 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum391 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum391 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140025) =
      [(38206, 2), (38207, 2), (38208, 2)])

/-- Fully split scalar CSR row 140026, above 457679. -/
theorem row_140026 : ordinaryPi (FullData.A.row (140026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457679) := ⟨Elkies28.K28Q051.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140026 : Fin 149155) 457679
    Elkies28.K28Q051.datum395.translatedRoot Elkies28.K28Q051.datum396.translatedRoot Elkies28.K28Q051.datum397.translatedRoot
    Elkies28.K28Q051.datum395.exponent Elkies28.K28Q051.datum396.exponent Elkies28.K28Q051.datum397.exponent
    Elkies28.K28Q051.datum395.root Elkies28.K28Q051.datum396.root Elkies28.K28Q051.datum397.root
    38212 38213 38214
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum395 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum395 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum396 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum396 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum397 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum397 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38214, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140026) =
      [(38212, 2), (38213, 2), (38214, 2)])

/-- Fully split scalar CSR row 140027, above 457697. -/
theorem row_140027 : ordinaryPi (FullData.A.row (140027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457697) := ⟨Elkies28.K28Q051.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140027 : Fin 149155) 457697
    Elkies28.K28Q051.datum399.translatedRoot Elkies28.K28Q052.datum000.translatedRoot Elkies28.K28Q052.datum001.translatedRoot
    Elkies28.K28Q051.datum399.exponent Elkies28.K28Q052.datum000.exponent Elkies28.K28Q052.datum001.exponent
    Elkies28.K28Q051.datum399.root Elkies28.K28Q052.datum000.root Elkies28.K28Q052.datum001.root
    38216 38217 38218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum399 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum399 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum000 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum000 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum001 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum001 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140027) =
      [(38216, 2), (38217, 2), (38218, 2)])

/-- Fully split scalar CSR row 140028, above 457739. -/
theorem row_140028 : ordinaryPi (FullData.A.row (140028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457739) := ⟨Elkies28.K28Q052.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140028 : Fin 149155) 457739
    Elkies28.K28Q052.datum003.translatedRoot Elkies28.K28Q052.datum004.translatedRoot Elkies28.K28Q052.datum005.translatedRoot
    Elkies28.K28Q052.datum003.exponent Elkies28.K28Q052.datum004.exponent Elkies28.K28Q052.datum005.exponent
    Elkies28.K28Q052.datum003.root Elkies28.K28Q052.datum004.root Elkies28.K28Q052.datum005.root
    38220 38221 38222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum003 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum003 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum004 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum004 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum005 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum005 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140028) =
      [(38220, 2), (38221, 2), (38222, 2)])

/-- Fully split scalar CSR row 140029, above 457757. -/
theorem row_140029 : ordinaryPi (FullData.A.row (140029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457757) := ⟨Elkies28.K28Q052.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140029 : Fin 149155) 457757
    Elkies28.K28Q052.datum006.translatedRoot Elkies28.K28Q052.datum007.translatedRoot Elkies28.K28Q052.datum008.translatedRoot
    Elkies28.K28Q052.datum006.exponent Elkies28.K28Q052.datum007.exponent Elkies28.K28Q052.datum008.exponent
    Elkies28.K28Q052.datum006.root Elkies28.K28Q052.datum007.root Elkies28.K28Q052.datum008.root
    38223 38224 38225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum006 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum006 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum007 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum007 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum008 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum008 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140029) =
      [(38223, 2), (38224, 2), (38225, 2)])

/-- Fully split scalar CSR row 140030, above 457799. -/
theorem row_140030 : ordinaryPi (FullData.A.row (140030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 457799) := ⟨Elkies28.K28Q052.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140030 : Fin 149155) 457799
    Elkies28.K28Q052.datum010.translatedRoot Elkies28.K28Q052.datum011.translatedRoot Elkies28.K28Q052.datum012.translatedRoot
    Elkies28.K28Q052.datum010.exponent Elkies28.K28Q052.datum011.exponent Elkies28.K28Q052.datum012.exponent
    Elkies28.K28Q052.datum010.root Elkies28.K28Q052.datum011.root Elkies28.K28Q052.datum012.root
    38227 38228 38229
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum010 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum010 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum011 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum011 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum012 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum012 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38229, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140030) =
      [(38227, 2), (38228, 2), (38229, 2)])

/-- Fully split scalar CSR row 140031, above 458009. -/
theorem row_140031 : ordinaryPi (FullData.A.row (140031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 458009) := ⟨Elkies28.K28Q052.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140031 : Fin 149155) 458009
    Elkies28.K28Q052.datum020.translatedRoot Elkies28.K28Q052.datum021.translatedRoot Elkies28.K28Q052.datum022.translatedRoot
    Elkies28.K28Q052.datum020.exponent Elkies28.K28Q052.datum021.exponent Elkies28.K28Q052.datum022.exponent
    Elkies28.K28Q052.datum020.root Elkies28.K28Q052.datum021.root Elkies28.K28Q052.datum022.root
    38237 38238 38239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum020 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum020 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum021 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum021 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum022 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum022 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140031) =
      [(38237, 2), (38238, 2), (38239, 2)])

/-- Fully split scalar CSR row 140032, above 458189. -/
theorem row_140032 : ordinaryPi (FullData.A.row (140032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 458189) := ⟨Elkies28.K28Q052.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140032 : Fin 149155) 458189
    Elkies28.K28Q052.datum027.translatedRoot Elkies28.K28Q052.datum028.translatedRoot Elkies28.K28Q052.datum029.translatedRoot
    Elkies28.K28Q052.datum027.exponent Elkies28.K28Q052.datum028.exponent Elkies28.K28Q052.datum029.exponent
    Elkies28.K28Q052.datum027.root Elkies28.K28Q052.datum028.root Elkies28.K28Q052.datum029.root
    38244 38245 38246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum027 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum027 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum027 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum028 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum028 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum028 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum029 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum029 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum029 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140032) =
      [(38244, 2), (38245, 2), (38246, 2)])

/-- Fully split scalar CSR row 140033, above 458377. -/
theorem row_140033 : ordinaryPi (FullData.A.row (140033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 458377) := ⟨Elkies28.K28Q052.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140033 : Fin 149155) 458377
    Elkies28.K28Q052.datum037.translatedRoot Elkies28.K28Q052.datum038.translatedRoot Elkies28.K28Q052.datum039.translatedRoot
    Elkies28.K28Q052.datum037.exponent Elkies28.K28Q052.datum038.exponent Elkies28.K28Q052.datum039.exponent
    Elkies28.K28Q052.datum037.root Elkies28.K28Q052.datum038.root Elkies28.K28Q052.datum039.root
    38254 38255 38256
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum037 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum037 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum038 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum038 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum039 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum039 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38256, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140033) =
      [(38254, 2), (38255, 2), (38256, 2)])

/-- Fully split scalar CSR row 140034, above 458477. -/
theorem row_140034 : ordinaryPi (FullData.A.row (140034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 458477) := ⟨Elkies28.K28Q052.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140034 : Fin 149155) 458477
    Elkies28.K28Q052.datum042.translatedRoot Elkies28.K28Q052.datum043.translatedRoot Elkies28.K28Q052.datum044.translatedRoot
    Elkies28.K28Q052.datum042.exponent Elkies28.K28Q052.datum043.exponent Elkies28.K28Q052.datum044.exponent
    Elkies28.K28Q052.datum042.root Elkies28.K28Q052.datum043.root Elkies28.K28Q052.datum044.root
    38259 38260 38261
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum042 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum042 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum043 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum043 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum044 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum044 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38261, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140034) =
      [(38259, 2), (38260, 2), (38261, 2)])

/-- Fully split scalar CSR row 140035, above 458599. -/
theorem row_140035 : ordinaryPi (FullData.A.row (140035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 458599) := ⟨Elkies28.K28Q052.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140035 : Fin 149155) 458599
    Elkies28.K28Q052.datum050.translatedRoot Elkies28.K28Q052.datum051.translatedRoot Elkies28.K28Q052.datum052.translatedRoot
    Elkies28.K28Q052.datum050.exponent Elkies28.K28Q052.datum051.exponent Elkies28.K28Q052.datum052.exponent
    Elkies28.K28Q052.datum050.root Elkies28.K28Q052.datum051.root Elkies28.K28Q052.datum052.root
    38267 38268 38269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum050 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum050 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum051 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum051 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum052 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum052 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140035) =
      [(38267, 2), (38268, 2), (38269, 2)])

/-- Fully split scalar CSR row 140036, above 458791. -/
theorem row_140036 : ordinaryPi (FullData.A.row (140036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 458791) := ⟨Elkies28.K28Q052.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140036 : Fin 149155) 458791
    Elkies28.K28Q052.datum058.translatedRoot Elkies28.K28Q052.datum059.translatedRoot Elkies28.K28Q052.datum060.translatedRoot
    Elkies28.K28Q052.datum058.exponent Elkies28.K28Q052.datum059.exponent Elkies28.K28Q052.datum060.exponent
    Elkies28.K28Q052.datum058.root Elkies28.K28Q052.datum059.root Elkies28.K28Q052.datum060.root
    38275 38276 38277
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum058 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum058 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum059 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum059 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum060 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum060 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38277, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140036) =
      [(38275, 2), (38276, 2), (38277, 2)])

/-- Fully split scalar CSR row 140037, above 458807. -/
theorem row_140037 : ordinaryPi (FullData.A.row (140037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 458807) := ⟨Elkies28.K28Q052.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140037 : Fin 149155) 458807
    Elkies28.K28Q052.datum061.translatedRoot Elkies28.K28Q052.datum062.translatedRoot Elkies28.K28Q052.datum063.translatedRoot
    Elkies28.K28Q052.datum061.exponent Elkies28.K28Q052.datum062.exponent Elkies28.K28Q052.datum063.exponent
    Elkies28.K28Q052.datum061.root Elkies28.K28Q052.datum062.root Elkies28.K28Q052.datum063.root
    38278 38279 38280
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum061 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum061 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum062 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum062 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum063 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum063 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38280, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140037) =
      [(38278, 2), (38279, 2), (38280, 2)])

/-- Fully split scalar CSR row 140038, above 458819. -/
theorem row_140038 : ordinaryPi (FullData.A.row (140038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 458819) := ⟨Elkies28.K28Q052.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140038 : Fin 149155) 458819
    Elkies28.K28Q052.datum064.translatedRoot Elkies28.K28Q052.datum065.translatedRoot Elkies28.K28Q052.datum066.translatedRoot
    Elkies28.K28Q052.datum064.exponent Elkies28.K28Q052.datum065.exponent Elkies28.K28Q052.datum066.exponent
    Elkies28.K28Q052.datum064.root Elkies28.K28Q052.datum065.root Elkies28.K28Q052.datum066.root
    38281 38282 38283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum064 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum064 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum065 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum065 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum066 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum066 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140038) =
      [(38281, 2), (38282, 2), (38283, 2)])

/-- Fully split scalar CSR row 140039, above 458897. -/
theorem row_140039 : ordinaryPi (FullData.A.row (140039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 458897) := ⟨Elkies28.K28Q052.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140039 : Fin 149155) 458897
    Elkies28.K28Q052.datum070.translatedRoot Elkies28.K28Q052.datum071.translatedRoot Elkies28.K28Q052.datum072.translatedRoot
    Elkies28.K28Q052.datum070.exponent Elkies28.K28Q052.datum071.exponent Elkies28.K28Q052.datum072.exponent
    Elkies28.K28Q052.datum070.root Elkies28.K28Q052.datum071.root Elkies28.K28Q052.datum072.root
    38287 38288 38289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum070 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum070 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum071 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum071 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum072 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum072 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140039) =
      [(38287, 2), (38288, 2), (38289, 2)])

/-- Fully split scalar CSR row 140040, above 459013. -/
theorem row_140040 : ordinaryPi (FullData.A.row (140040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459013) := ⟨Elkies28.K28Q052.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140040 : Fin 149155) 459013
    Elkies28.K28Q052.datum079.translatedRoot Elkies28.K28Q052.datum080.translatedRoot Elkies28.K28Q052.datum081.translatedRoot
    Elkies28.K28Q052.datum079.exponent Elkies28.K28Q052.datum080.exponent Elkies28.K28Q052.datum081.exponent
    Elkies28.K28Q052.datum079.root Elkies28.K28Q052.datum080.root Elkies28.K28Q052.datum081.root
    38296 38297 38298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum079 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum079 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum080 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum080 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum081 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum081 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140040) =
      [(38296, 2), (38297, 2), (38298, 2)])

/-- Fully split scalar CSR row 140041, above 459089. -/
theorem row_140041 : ordinaryPi (FullData.A.row (140041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459089) := ⟨Elkies28.K28Q052.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140041 : Fin 149155) 459089
    Elkies28.K28Q052.datum084.translatedRoot Elkies28.K28Q052.datum085.translatedRoot Elkies28.K28Q052.datum086.translatedRoot
    Elkies28.K28Q052.datum084.exponent Elkies28.K28Q052.datum085.exponent Elkies28.K28Q052.datum086.exponent
    Elkies28.K28Q052.datum084.root Elkies28.K28Q052.datum085.root Elkies28.K28Q052.datum086.root
    38301 38302 38303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum084 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum084 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum085 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum085 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum086 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum086 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140041) =
      [(38301, 2), (38302, 2), (38303, 2)])

/-- Fully split scalar CSR row 140042, above 459091. -/
theorem row_140042 : ordinaryPi (FullData.A.row (140042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459091) := ⟨Elkies28.K28Q052.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140042 : Fin 149155) 459091
    Elkies28.K28Q052.datum087.translatedRoot Elkies28.K28Q052.datum088.translatedRoot Elkies28.K28Q052.datum089.translatedRoot
    Elkies28.K28Q052.datum087.exponent Elkies28.K28Q052.datum088.exponent Elkies28.K28Q052.datum089.exponent
    Elkies28.K28Q052.datum087.root Elkies28.K28Q052.datum088.root Elkies28.K28Q052.datum089.root
    38304 38305 38306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum087 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum087 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum087 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum088 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum088 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum089 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum089 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140042) =
      [(38304, 2), (38305, 2), (38306, 2)])

/-- Fully split scalar CSR row 140043, above 459167. -/
theorem row_140043 : ordinaryPi (FullData.A.row (140043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459167) := ⟨Elkies28.K28Q052.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140043 : Fin 149155) 459167
    Elkies28.K28Q052.datum091.translatedRoot Elkies28.K28Q052.datum092.translatedRoot Elkies28.K28Q052.datum093.translatedRoot
    Elkies28.K28Q052.datum091.exponent Elkies28.K28Q052.datum092.exponent Elkies28.K28Q052.datum093.exponent
    Elkies28.K28Q052.datum091.root Elkies28.K28Q052.datum092.root Elkies28.K28Q052.datum093.root
    38308 38309 38310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum091 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum091 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum092 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum092 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum093 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum093 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140043) =
      [(38308, 2), (38309, 2), (38310, 2)])

/-- Fully split scalar CSR row 140044, above 459223. -/
theorem row_140044 : ordinaryPi (FullData.A.row (140044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459223) := ⟨Elkies28.K28Q052.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140044 : Fin 149155) 459223
    Elkies28.K28Q052.datum097.translatedRoot Elkies28.K28Q052.datum098.translatedRoot Elkies28.K28Q052.datum099.translatedRoot
    Elkies28.K28Q052.datum097.exponent Elkies28.K28Q052.datum098.exponent Elkies28.K28Q052.datum099.exponent
    Elkies28.K28Q052.datum097.root Elkies28.K28Q052.datum098.root Elkies28.K28Q052.datum099.root
    38314 38315 38316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum097 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum097 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum098 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum098 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum098 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum099 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum099 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140044) =
      [(38314, 2), (38315, 2), (38316, 2)])

/-- Fully split scalar CSR row 140045, above 459301. -/
theorem row_140045 : ordinaryPi (FullData.A.row (140045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 459301) := ⟨Elkies28.K28Q052.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140045 : Fin 149155) 459301
    Elkies28.K28Q052.datum101.translatedRoot Elkies28.K28Q052.datum102.translatedRoot Elkies28.K28Q052.datum103.translatedRoot
    Elkies28.K28Q052.datum101.exponent Elkies28.K28Q052.datum102.exponent Elkies28.K28Q052.datum103.exponent
    Elkies28.K28Q052.datum101.root Elkies28.K28Q052.datum102.root Elkies28.K28Q052.datum103.root
    38318 38319 38320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum101 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum101 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum102 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum102 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum103 ∈ Elkies28.K28C191.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum103 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨38320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140045) =
      [(38318, 2), (38319, 2), (38320, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
