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
/-- Fully split scalar CSR row 138346, above 326593. -/
theorem row_138346 : ordinaryPi (FullData.A.row (138346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 326593) := ⟨Elkies28.K28Q026.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138346 : Fin 149155) 326593
    Elkies28.K28Q026.datum325.translatedRoot Elkies28.K28Q026.datum326.translatedRoot Elkies28.K28Q026.datum327.translatedRoot
    Elkies28.K28Q026.datum325.exponent Elkies28.K28Q026.datum326.exponent Elkies28.K28Q026.datum327.exponent
    Elkies28.K28Q026.datum325.root Elkies28.K28Q026.datum326.root Elkies28.K28Q026.datum327.root
    28142 28143 28144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum325 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum325 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum326 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum326 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum327 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum327 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138346) =
      [(28142, 2), (28143, 2), (28144, 2)])

/-- Fully split scalar CSR row 138347, above 326609. -/
theorem row_138347 : ordinaryPi (FullData.A.row (138347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 326609) := ⟨Elkies28.K28Q026.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138347 : Fin 149155) 326609
    Elkies28.K28Q026.datum328.translatedRoot Elkies28.K28Q026.datum329.translatedRoot Elkies28.K28Q026.datum330.translatedRoot
    Elkies28.K28Q026.datum328.exponent Elkies28.K28Q026.datum329.exponent Elkies28.K28Q026.datum330.exponent
    Elkies28.K28Q026.datum328.root Elkies28.K28Q026.datum329.root Elkies28.K28Q026.datum330.root
    28145 28146 28147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum328 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum328 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum329 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum329 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum330 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum330 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138347) =
      [(28145, 2), (28146, 2), (28147, 2)])

/-- Fully split scalar CSR row 138348, above 326663. -/
theorem row_138348 : ordinaryPi (FullData.A.row (138348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 326663) := ⟨Elkies28.K28Q026.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138348 : Fin 149155) 326663
    Elkies28.K28Q026.datum334.translatedRoot Elkies28.K28Q026.datum335.translatedRoot Elkies28.K28Q026.datum336.translatedRoot
    Elkies28.K28Q026.datum334.exponent Elkies28.K28Q026.datum335.exponent Elkies28.K28Q026.datum336.exponent
    Elkies28.K28Q026.datum334.root Elkies28.K28Q026.datum335.root Elkies28.K28Q026.datum336.root
    28151 28152 28153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum334 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum334 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum335 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum335 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum336 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum336 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138348) =
      [(28151, 2), (28152, 2), (28153, 2)])

/-- Fully split scalar CSR row 138349, above 326831. -/
theorem row_138349 : ordinaryPi (FullData.A.row (138349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 326831) := ⟨Elkies28.K28Q026.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138349 : Fin 149155) 326831
    Elkies28.K28Q026.datum343.translatedRoot Elkies28.K28Q026.datum344.translatedRoot Elkies28.K28Q026.datum345.translatedRoot
    Elkies28.K28Q026.datum343.exponent Elkies28.K28Q026.datum344.exponent Elkies28.K28Q026.datum345.exponent
    Elkies28.K28Q026.datum343.root Elkies28.K28Q026.datum344.root Elkies28.K28Q026.datum345.root
    28160 28161 28162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum343 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum343 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum344 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum344 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum345 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum345 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138349) =
      [(28160, 2), (28161, 2), (28162, 2)])

/-- Fully split scalar CSR row 138350, above 326869. -/
theorem row_138350 : ordinaryPi (FullData.A.row (138350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 326869) := ⟨Elkies28.K28Q026.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138350 : Fin 149155) 326869
    Elkies28.K28Q026.datum348.translatedRoot Elkies28.K28Q026.datum349.translatedRoot Elkies28.K28Q026.datum350.translatedRoot
    Elkies28.K28Q026.datum348.exponent Elkies28.K28Q026.datum349.exponent Elkies28.K28Q026.datum350.exponent
    Elkies28.K28Q026.datum348.root Elkies28.K28Q026.datum349.root Elkies28.K28Q026.datum350.root
    28165 28166 28167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum348 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum348 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum349 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum349 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum350 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum350 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138350) =
      [(28165, 2), (28166, 2), (28167, 2)])

/-- Fully split scalar CSR row 138351, above 326939. -/
theorem row_138351 : ordinaryPi (FullData.A.row (138351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 326939) := ⟨Elkies28.K28Q026.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138351 : Fin 149155) 326939
    Elkies28.K28Q026.datum354.translatedRoot Elkies28.K28Q026.datum355.translatedRoot Elkies28.K28Q026.datum356.translatedRoot
    Elkies28.K28Q026.datum354.exponent Elkies28.K28Q026.datum355.exponent Elkies28.K28Q026.datum356.exponent
    Elkies28.K28Q026.datum354.root Elkies28.K28Q026.datum355.root Elkies28.K28Q026.datum356.root
    28171 28172 28173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum354 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum354 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum355 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum355 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum356 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum356 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138351) =
      [(28171, 2), (28172, 2), (28173, 2)])

/-- Fully split scalar CSR row 138352, above 326941. -/
theorem row_138352 : ordinaryPi (FullData.A.row (138352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 326941) := ⟨Elkies28.K28Q026.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138352 : Fin 149155) 326941
    Elkies28.K28Q026.datum357.translatedRoot Elkies28.K28Q026.datum358.translatedRoot Elkies28.K28Q026.datum359.translatedRoot
    Elkies28.K28Q026.datum357.exponent Elkies28.K28Q026.datum358.exponent Elkies28.K28Q026.datum359.exponent
    Elkies28.K28Q026.datum357.root Elkies28.K28Q026.datum358.root Elkies28.K28Q026.datum359.root
    28174 28175 28176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum357 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum357 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum358 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum358 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum359 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum359 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138352) =
      [(28174, 2), (28175, 2), (28176, 2)])

/-- Fully split scalar CSR row 138353, above 327001. -/
theorem row_138353 : ordinaryPi (FullData.A.row (138353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327001) := ⟨Elkies28.K28Q026.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138353 : Fin 149155) 327001
    Elkies28.K28Q026.datum365.translatedRoot Elkies28.K28Q026.datum366.translatedRoot Elkies28.K28Q026.datum367.translatedRoot
    Elkies28.K28Q026.datum365.exponent Elkies28.K28Q026.datum366.exponent Elkies28.K28Q026.datum367.exponent
    Elkies28.K28Q026.datum365.root Elkies28.K28Q026.datum366.root Elkies28.K28Q026.datum367.root
    28182 28183 28184
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum365 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum365 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum366 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum366 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum367 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum367 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28184, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138353) =
      [(28182, 2), (28183, 2), (28184, 2)])

/-- Fully split scalar CSR row 138354, above 327023. -/
theorem row_138354 : ordinaryPi (FullData.A.row (138354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327023) := ⟨Elkies28.K28Q026.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138354 : Fin 149155) 327023
    Elkies28.K28Q026.datum370.translatedRoot Elkies28.K28Q026.datum371.translatedRoot Elkies28.K28Q026.datum372.translatedRoot
    Elkies28.K28Q026.datum370.exponent Elkies28.K28Q026.datum371.exponent Elkies28.K28Q026.datum372.exponent
    Elkies28.K28Q026.datum370.root Elkies28.K28Q026.datum371.root Elkies28.K28Q026.datum372.root
    28187 28188 28189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum370 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum370 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum371 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum371 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum372 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum372 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138354) =
      [(28187, 2), (28188, 2), (28189, 2)])

/-- Fully split scalar CSR row 138355, above 327179. -/
theorem row_138355 : ordinaryPi (FullData.A.row (138355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327179) := ⟨Elkies28.K28Q026.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138355 : Fin 149155) 327179
    Elkies28.K28Q026.datum375.translatedRoot Elkies28.K28Q026.datum376.translatedRoot Elkies28.K28Q026.datum377.translatedRoot
    Elkies28.K28Q026.datum375.exponent Elkies28.K28Q026.datum376.exponent Elkies28.K28Q026.datum377.exponent
    Elkies28.K28Q026.datum375.root Elkies28.K28Q026.datum376.root Elkies28.K28Q026.datum377.root
    28192 28193 28194
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum375 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum375 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum376 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum376 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum377 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum377 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28194, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138355) =
      [(28192, 2), (28193, 2), (28194, 2)])

/-- Fully split scalar CSR row 138356, above 327251. -/
theorem row_138356 : ordinaryPi (FullData.A.row (138356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327251) := ⟨Elkies28.K28Q026.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138356 : Fin 149155) 327251
    Elkies28.K28Q026.datum381.translatedRoot Elkies28.K28Q026.datum382.translatedRoot Elkies28.K28Q026.datum383.translatedRoot
    Elkies28.K28Q026.datum381.exponent Elkies28.K28Q026.datum382.exponent Elkies28.K28Q026.datum383.exponent
    Elkies28.K28Q026.datum381.root Elkies28.K28Q026.datum382.root Elkies28.K28Q026.datum383.root
    28198 28199 28200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum381 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum381 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum382 ∈ Elkies28.K28C140.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum382 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum383 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum383 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138356) =
      [(28198, 2), (28199, 2), (28200, 2)])

/-- Fully split scalar CSR row 138357, above 327311. -/
theorem row_138357 : ordinaryPi (FullData.A.row (138357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327311) := ⟨Elkies28.K28Q026.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138357 : Fin 149155) 327311
    Elkies28.K28Q026.datum387.translatedRoot Elkies28.K28Q026.datum388.translatedRoot Elkies28.K28Q026.datum389.translatedRoot
    Elkies28.K28Q026.datum387.exponent Elkies28.K28Q026.datum388.exponent Elkies28.K28Q026.datum389.exponent
    Elkies28.K28Q026.datum387.root Elkies28.K28Q026.datum388.root Elkies28.K28Q026.datum389.root
    28204 28205 28206
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum387 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum387 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum388 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum388 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum389 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum389 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28206, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138357) =
      [(28204, 2), (28205, 2), (28206, 2)])

/-- Fully split scalar CSR row 138358, above 327319. -/
theorem row_138358 : ordinaryPi (FullData.A.row (138358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327319) := ⟨Elkies28.K28Q026.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138358 : Fin 149155) 327319
    Elkies28.K28Q026.datum391.translatedRoot Elkies28.K28Q026.datum392.translatedRoot Elkies28.K28Q026.datum393.translatedRoot
    Elkies28.K28Q026.datum391.exponent Elkies28.K28Q026.datum392.exponent Elkies28.K28Q026.datum393.exponent
    Elkies28.K28Q026.datum391.root Elkies28.K28Q026.datum392.root Elkies28.K28Q026.datum393.root
    28208 28209 28210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum391 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum391 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum392 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum392 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum393 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum393 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138358) =
      [(28208, 2), (28209, 2), (28210, 2)])

/-- Fully split scalar CSR row 138359, above 327421. -/
theorem row_138359 : ordinaryPi (FullData.A.row (138359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327421) := ⟨Elkies28.K28Q027.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138359 : Fin 149155) 327421
    Elkies28.K28Q027.datum000.translatedRoot Elkies28.K28Q027.datum001.translatedRoot Elkies28.K28Q027.datum002.translatedRoot
    Elkies28.K28Q027.datum000.exponent Elkies28.K28Q027.datum001.exponent Elkies28.K28Q027.datum002.exponent
    Elkies28.K28Q027.datum000.root Elkies28.K28Q027.datum001.root Elkies28.K28Q027.datum002.root
    28217 28218 28219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum000 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum000 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum001 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum001 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum002 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum002 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138359) =
      [(28217, 2), (28218, 2), (28219, 2)])

/-- Fully split scalar CSR row 138360, above 327473. -/
theorem row_138360 : ordinaryPi (FullData.A.row (138360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327473) := ⟨Elkies28.K28Q027.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138360 : Fin 149155) 327473
    Elkies28.K28Q027.datum006.translatedRoot Elkies28.K28Q027.datum007.translatedRoot Elkies28.K28Q027.datum008.translatedRoot
    Elkies28.K28Q027.datum006.exponent Elkies28.K28Q027.datum007.exponent Elkies28.K28Q027.datum008.exponent
    Elkies28.K28Q027.datum006.root Elkies28.K28Q027.datum007.root Elkies28.K28Q027.datum008.root
    28223 28224 28225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum006 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum006 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum007 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum007 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum008 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum008 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138360) =
      [(28223, 2), (28224, 2), (28225, 2)])

/-- Fully split scalar CSR row 138361, above 327581. -/
theorem row_138361 : ordinaryPi (FullData.A.row (138361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327581) := ⟨Elkies28.K28Q027.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138361 : Fin 149155) 327581
    Elkies28.K28Q027.datum013.translatedRoot Elkies28.K28Q027.datum014.translatedRoot Elkies28.K28Q027.datum015.translatedRoot
    Elkies28.K28Q027.datum013.exponent Elkies28.K28Q027.datum014.exponent Elkies28.K28Q027.datum015.exponent
    Elkies28.K28Q027.datum013.root Elkies28.K28Q027.datum014.root Elkies28.K28Q027.datum015.root
    28230 28231 28232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum013 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum013 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum014 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum014 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum015 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum015 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138361) =
      [(28230, 2), (28231, 2), (28232, 2)])

/-- Fully split scalar CSR row 138362, above 327599. -/
theorem row_138362 : ordinaryPi (FullData.A.row (138362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327599) := ⟨Elkies28.K28Q027.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138362 : Fin 149155) 327599
    Elkies28.K28Q027.datum017.translatedRoot Elkies28.K28Q027.datum018.translatedRoot Elkies28.K28Q027.datum019.translatedRoot
    Elkies28.K28Q027.datum017.exponent Elkies28.K28Q027.datum018.exponent Elkies28.K28Q027.datum019.exponent
    Elkies28.K28Q027.datum017.root Elkies28.K28Q027.datum018.root Elkies28.K28Q027.datum019.root
    28234 28235 28236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum017 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum017 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum018 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum018 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum019 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum019 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138362) =
      [(28234, 2), (28235, 2), (28236, 2)])

/-- Fully split scalar CSR row 138363, above 327689. -/
theorem row_138363 : ordinaryPi (FullData.A.row (138363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327689) := ⟨Elkies28.K28Q027.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138363 : Fin 149155) 327689
    Elkies28.K28Q027.datum024.translatedRoot Elkies28.K28Q027.datum025.translatedRoot Elkies28.K28Q027.datum026.translatedRoot
    Elkies28.K28Q027.datum024.exponent Elkies28.K28Q027.datum025.exponent Elkies28.K28Q027.datum026.exponent
    Elkies28.K28Q027.datum024.root Elkies28.K28Q027.datum025.root Elkies28.K28Q027.datum026.root
    28241 28242 28243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum024 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum024 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum025 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum025 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum026 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum026 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138363) =
      [(28241, 2), (28242, 2), (28243, 2)])

/-- Fully split scalar CSR row 138364, above 327839. -/
theorem row_138364 : ordinaryPi (FullData.A.row (138364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327839) := ⟨Elkies28.K28Q027.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138364 : Fin 149155) 327839
    Elkies28.K28Q027.datum034.translatedRoot Elkies28.K28Q027.datum035.translatedRoot Elkies28.K28Q027.datum036.translatedRoot
    Elkies28.K28Q027.datum034.exponent Elkies28.K28Q027.datum035.exponent Elkies28.K28Q027.datum036.exponent
    Elkies28.K28Q027.datum034.root Elkies28.K28Q027.datum035.root Elkies28.K28Q027.datum036.root
    28251 28252 28253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum034 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum034 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum034 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum035 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum035 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum035 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum036 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum036 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138364) =
      [(28251, 2), (28252, 2), (28253, 2)])

/-- Fully split scalar CSR row 138365, above 327923. -/
theorem row_138365 : ordinaryPi (FullData.A.row (138365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327923) := ⟨Elkies28.K28Q027.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138365 : Fin 149155) 327923
    Elkies28.K28Q027.datum041.translatedRoot Elkies28.K28Q027.datum042.translatedRoot Elkies28.K28Q027.datum043.translatedRoot
    Elkies28.K28Q027.datum041.exponent Elkies28.K28Q027.datum042.exponent Elkies28.K28Q027.datum043.exponent
    Elkies28.K28Q027.datum041.root Elkies28.K28Q027.datum042.root Elkies28.K28Q027.datum043.root
    28258 28259 28260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum041 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum041 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum041 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum042 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum042 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum043 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum043 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138365) =
      [(28258, 2), (28259, 2), (28260, 2)])

/-- Fully split scalar CSR row 138366, above 327967. -/
theorem row_138366 : ordinaryPi (FullData.A.row (138366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327967) := ⟨Elkies28.K28Q027.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138366 : Fin 149155) 327967
    Elkies28.K28Q027.datum046.translatedRoot Elkies28.K28Q027.datum047.translatedRoot Elkies28.K28Q027.datum048.translatedRoot
    Elkies28.K28Q027.datum046.exponent Elkies28.K28Q027.datum047.exponent Elkies28.K28Q027.datum048.exponent
    Elkies28.K28Q027.datum046.root Elkies28.K28Q027.datum047.root Elkies28.K28Q027.datum048.root
    28263 28264 28265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum046 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum046 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum047 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum047 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum048 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum048 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138366) =
      [(28263, 2), (28264, 2), (28265, 2)])

/-- Fully split scalar CSR row 138367, above 327983. -/
theorem row_138367 : ordinaryPi (FullData.A.row (138367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 327983) := ⟨Elkies28.K28Q027.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138367 : Fin 149155) 327983
    Elkies28.K28Q027.datum050.translatedRoot Elkies28.K28Q027.datum051.translatedRoot Elkies28.K28Q027.datum052.translatedRoot
    Elkies28.K28Q027.datum050.exponent Elkies28.K28Q027.datum051.exponent Elkies28.K28Q027.datum052.exponent
    Elkies28.K28Q027.datum050.root Elkies28.K28Q027.datum051.root Elkies28.K28Q027.datum052.root
    28267 28268 28269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum050 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum050 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum051 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum051 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum052 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum052 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138367) =
      [(28267, 2), (28268, 2), (28269, 2)])

/-- Fully split scalar CSR row 138368, above 328067. -/
theorem row_138368 : ordinaryPi (FullData.A.row (138368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 328067) := ⟨Elkies28.K28Q027.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138368 : Fin 149155) 328067
    Elkies28.K28Q027.datum056.translatedRoot Elkies28.K28Q027.datum057.translatedRoot Elkies28.K28Q027.datum058.translatedRoot
    Elkies28.K28Q027.datum056.exponent Elkies28.K28Q027.datum057.exponent Elkies28.K28Q027.datum058.exponent
    Elkies28.K28Q027.datum056.root Elkies28.K28Q027.datum057.root Elkies28.K28Q027.datum058.root
    28273 28274 28275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum056 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum056 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum057 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum057 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum058 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum058 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138368) =
      [(28273, 2), (28274, 2), (28275, 2)])

/-- Fully split scalar CSR row 138369, above 328093. -/
theorem row_138369 : ordinaryPi (FullData.A.row (138369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 328093) := ⟨Elkies28.K28Q027.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138369 : Fin 149155) 328093
    Elkies28.K28Q027.datum059.translatedRoot Elkies28.K28Q027.datum060.translatedRoot Elkies28.K28Q027.datum061.translatedRoot
    Elkies28.K28Q027.datum059.exponent Elkies28.K28Q027.datum060.exponent Elkies28.K28Q027.datum061.exponent
    Elkies28.K28Q027.datum059.root Elkies28.K28Q027.datum060.root Elkies28.K28Q027.datum061.root
    28276 28277 28278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum059 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum059 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum060 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum060 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum061 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum061 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138369) =
      [(28276, 2), (28277, 2), (28278, 2)])

/-- Fully split scalar CSR row 138370, above 328109. -/
theorem row_138370 : ordinaryPi (FullData.A.row (138370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 328109) := ⟨Elkies28.K28Q027.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138370 : Fin 149155) 328109
    Elkies28.K28Q027.datum063.translatedRoot Elkies28.K28Q027.datum064.translatedRoot Elkies28.K28Q027.datum065.translatedRoot
    Elkies28.K28Q027.datum063.exponent Elkies28.K28Q027.datum064.exponent Elkies28.K28Q027.datum065.exponent
    Elkies28.K28Q027.datum063.root Elkies28.K28Q027.datum064.root Elkies28.K28Q027.datum065.root
    28280 28281 28282
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum063 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum063 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum064 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum064 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum065 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum065 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28282, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138370) =
      [(28280, 2), (28281, 2), (28282, 2)])

/-- Fully split scalar CSR row 138371, above 328291. -/
theorem row_138371 : ordinaryPi (FullData.A.row (138371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 328291) := ⟨Elkies28.K28Q027.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138371 : Fin 149155) 328291
    Elkies28.K28Q027.datum073.translatedRoot Elkies28.K28Q027.datum074.translatedRoot Elkies28.K28Q027.datum075.translatedRoot
    Elkies28.K28Q027.datum073.exponent Elkies28.K28Q027.datum074.exponent Elkies28.K28Q027.datum075.exponent
    Elkies28.K28Q027.datum073.root Elkies28.K28Q027.datum074.root Elkies28.K28Q027.datum075.root
    28290 28291 28292
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum073 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum073 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum074 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum074 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum075 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum075 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28292, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138371) =
      [(28290, 2), (28291, 2), (28292, 2)])

/-- Fully split scalar CSR row 138372, above 328303. -/
theorem row_138372 : ordinaryPi (FullData.A.row (138372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 328303) := ⟨Elkies28.K28Q027.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138372 : Fin 149155) 328303
    Elkies28.K28Q027.datum076.translatedRoot Elkies28.K28Q027.datum077.translatedRoot Elkies28.K28Q027.datum078.translatedRoot
    Elkies28.K28Q027.datum076.exponent Elkies28.K28Q027.datum077.exponent Elkies28.K28Q027.datum078.exponent
    Elkies28.K28Q027.datum076.root Elkies28.K28Q027.datum077.root Elkies28.K28Q027.datum078.root
    28293 28294 28295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum076 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum076 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum077 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum077 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum078 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum078 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138372) =
      [(28293, 2), (28294, 2), (28295, 2)])

/-- Fully split scalar CSR row 138373, above 328333. -/
theorem row_138373 : ordinaryPi (FullData.A.row (138373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 328333) := ⟨Elkies28.K28Q027.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138373 : Fin 149155) 328333
    Elkies28.K28Q027.datum080.translatedRoot Elkies28.K28Q027.datum081.translatedRoot Elkies28.K28Q027.datum082.translatedRoot
    Elkies28.K28Q027.datum080.exponent Elkies28.K28Q027.datum081.exponent Elkies28.K28Q027.datum082.exponent
    Elkies28.K28Q027.datum080.root Elkies28.K28Q027.datum081.root Elkies28.K28Q027.datum082.root
    28297 28298 28299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum080 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum080 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum081 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum081 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum082 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum082 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum082 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138373) =
      [(28297, 2), (28298, 2), (28299, 2)])

/-- Fully split scalar CSR row 138374, above 328439. -/
theorem row_138374 : ordinaryPi (FullData.A.row (138374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 328439) := ⟨Elkies28.K28Q027.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138374 : Fin 149155) 328439
    Elkies28.K28Q027.datum089.translatedRoot Elkies28.K28Q027.datum090.translatedRoot Elkies28.K28Q027.datum091.translatedRoot
    Elkies28.K28Q027.datum089.exponent Elkies28.K28Q027.datum090.exponent Elkies28.K28Q027.datum091.exponent
    Elkies28.K28Q027.datum089.root Elkies28.K28Q027.datum090.root Elkies28.K28Q027.datum091.root
    28306 28307 28308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum089 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum089 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum090 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum090 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum091 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum091 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138374) =
      [(28306, 2), (28307, 2), (28308, 2)])

/-- Fully split scalar CSR row 138375, above 328579. -/
theorem row_138375 : ordinaryPi (FullData.A.row (138375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 328579) := ⟨Elkies28.K28Q027.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138375 : Fin 149155) 328579
    Elkies28.K28Q027.datum095.translatedRoot Elkies28.K28Q027.datum096.translatedRoot Elkies28.K28Q027.datum097.translatedRoot
    Elkies28.K28Q027.datum095.exponent Elkies28.K28Q027.datum096.exponent Elkies28.K28Q027.datum097.exponent
    Elkies28.K28Q027.datum095.root Elkies28.K28Q027.datum096.root Elkies28.K28Q027.datum097.root
    28312 28313 28314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum095 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum095 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum096 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum096 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum097 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum097 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138375) =
      [(28312, 2), (28313, 2), (28314, 2)])

/-- Fully split scalar CSR row 138376, above 328829. -/
theorem row_138376 : ordinaryPi (FullData.A.row (138376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 328829) := ⟨Elkies28.K28Q027.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138376 : Fin 149155) 328829
    Elkies28.K28Q027.datum109.translatedRoot Elkies28.K28Q027.datum110.translatedRoot Elkies28.K28Q027.datum111.translatedRoot
    Elkies28.K28Q027.datum109.exponent Elkies28.K28Q027.datum110.exponent Elkies28.K28Q027.datum111.exponent
    Elkies28.K28Q027.datum109.root Elkies28.K28Q027.datum110.root Elkies28.K28Q027.datum111.root
    28326 28327 28328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum109 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum109 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum110 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum110 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum111 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum111 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138376) =
      [(28326, 2), (28327, 2), (28328, 2)])

/-- Fully split scalar CSR row 138377, above 328847. -/
theorem row_138377 : ordinaryPi (FullData.A.row (138377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 328847) := ⟨Elkies28.K28Q027.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138377 : Fin 149155) 328847
    Elkies28.K28Q027.datum113.translatedRoot Elkies28.K28Q027.datum114.translatedRoot Elkies28.K28Q027.datum115.translatedRoot
    Elkies28.K28Q027.datum113.exponent Elkies28.K28Q027.datum114.exponent Elkies28.K28Q027.datum115.exponent
    Elkies28.K28Q027.datum113.root Elkies28.K28Q027.datum114.root Elkies28.K28Q027.datum115.root
    28330 28331 28332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum113 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum113 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum114 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum114 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum115 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum115 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138377) =
      [(28330, 2), (28331, 2), (28332, 2)])

/-- Fully split scalar CSR row 138378, above 329053. -/
theorem row_138378 : ordinaryPi (FullData.A.row (138378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329053) := ⟨Elkies28.K28Q027.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138378 : Fin 149155) 329053
    Elkies28.K28Q027.datum123.translatedRoot Elkies28.K28Q027.datum124.translatedRoot Elkies28.K28Q027.datum125.translatedRoot
    Elkies28.K28Q027.datum123.exponent Elkies28.K28Q027.datum124.exponent Elkies28.K28Q027.datum125.exponent
    Elkies28.K28Q027.datum123.root Elkies28.K28Q027.datum124.root Elkies28.K28Q027.datum125.root
    28340 28341 28342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum123 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum123 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum124 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum124 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum125 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum125 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138378) =
      [(28340, 2), (28341, 2), (28342, 2)])

/-- Fully split scalar CSR row 138379, above 329083. -/
theorem row_138379 : ordinaryPi (FullData.A.row (138379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329083) := ⟨Elkies28.K28Q027.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138379 : Fin 149155) 329083
    Elkies28.K28Q027.datum126.translatedRoot Elkies28.K28Q027.datum127.translatedRoot Elkies28.K28Q027.datum128.translatedRoot
    Elkies28.K28Q027.datum126.exponent Elkies28.K28Q027.datum127.exponent Elkies28.K28Q027.datum128.exponent
    Elkies28.K28Q027.datum126.root Elkies28.K28Q027.datum127.root Elkies28.K28Q027.datum128.root
    28343 28344 28345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum126 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum126 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum126 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum127 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum127 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum128 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum128 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138379) =
      [(28343, 2), (28344, 2), (28345, 2)])

/-- Fully split scalar CSR row 138380, above 329123. -/
theorem row_138380 : ordinaryPi (FullData.A.row (138380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329123) := ⟨Elkies28.K28Q027.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138380 : Fin 149155) 329123
    Elkies28.K28Q027.datum130.translatedRoot Elkies28.K28Q027.datum131.translatedRoot Elkies28.K28Q027.datum132.translatedRoot
    Elkies28.K28Q027.datum130.exponent Elkies28.K28Q027.datum131.exponent Elkies28.K28Q027.datum132.exponent
    Elkies28.K28Q027.datum130.root Elkies28.K28Q027.datum131.root Elkies28.K28Q027.datum132.root
    28347 28348 28349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum130 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum130 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum130 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum131 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum131 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum132 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum132 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum132 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138380) =
      [(28347, 2), (28348, 2), (28349, 2)])

/-- Fully split scalar CSR row 138381, above 329209. -/
theorem row_138381 : ordinaryPi (FullData.A.row (138381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329209) := ⟨Elkies28.K28Q027.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138381 : Fin 149155) 329209
    Elkies28.K28Q027.datum135.translatedRoot Elkies28.K28Q027.datum136.translatedRoot Elkies28.K28Q027.datum137.translatedRoot
    Elkies28.K28Q027.datum135.exponent Elkies28.K28Q027.datum136.exponent Elkies28.K28Q027.datum137.exponent
    Elkies28.K28Q027.datum135.root Elkies28.K28Q027.datum136.root Elkies28.K28Q027.datum137.root
    28352 28353 28354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum135 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum135 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum136 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum136 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum137 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum137 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138381) =
      [(28352, 2), (28353, 2), (28354, 2)])

/-- Fully split scalar CSR row 138382, above 329233. -/
theorem row_138382 : ordinaryPi (FullData.A.row (138382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329233) := ⟨Elkies28.K28Q027.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138382 : Fin 149155) 329233
    Elkies28.K28Q027.datum138.translatedRoot Elkies28.K28Q027.datum139.translatedRoot Elkies28.K28Q027.datum140.translatedRoot
    Elkies28.K28Q027.datum138.exponent Elkies28.K28Q027.datum139.exponent Elkies28.K28Q027.datum140.exponent
    Elkies28.K28Q027.datum138.root Elkies28.K28Q027.datum139.root Elkies28.K28Q027.datum140.root
    28355 28356 28357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum138 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum138 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum139 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum139 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum140 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum140 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138382) =
      [(28355, 2), (28356, 2), (28357, 2)])

/-- Fully split scalar CSR row 138383, above 329267. -/
theorem row_138383 : ordinaryPi (FullData.A.row (138383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329267) := ⟨Elkies28.K28Q027.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138383 : Fin 149155) 329267
    Elkies28.K28Q027.datum142.translatedRoot Elkies28.K28Q027.datum143.translatedRoot Elkies28.K28Q027.datum144.translatedRoot
    Elkies28.K28Q027.datum142.exponent Elkies28.K28Q027.datum143.exponent Elkies28.K28Q027.datum144.exponent
    Elkies28.K28Q027.datum142.root Elkies28.K28Q027.datum143.root Elkies28.K28Q027.datum144.root
    28359 28360 28361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum142 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum142 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum143 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum143 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum143 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum144 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum144 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138383) =
      [(28359, 2), (28360, 2), (28361, 2)])

/-- Fully split scalar CSR row 138384, above 329269. -/
theorem row_138384 : ordinaryPi (FullData.A.row (138384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329269) := ⟨Elkies28.K28Q027.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138384 : Fin 149155) 329269
    Elkies28.K28Q027.datum145.translatedRoot Elkies28.K28Q027.datum146.translatedRoot Elkies28.K28Q027.datum147.translatedRoot
    Elkies28.K28Q027.datum145.exponent Elkies28.K28Q027.datum146.exponent Elkies28.K28Q027.datum147.exponent
    Elkies28.K28Q027.datum145.root Elkies28.K28Q027.datum146.root Elkies28.K28Q027.datum147.root
    28362 28363 28364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum145 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum145 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum146 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum146 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum147 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum147 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138384) =
      [(28362, 2), (28363, 2), (28364, 2)])

/-- Fully split scalar CSR row 138385, above 329281. -/
theorem row_138385 : ordinaryPi (FullData.A.row (138385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329281) := ⟨Elkies28.K28Q027.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138385 : Fin 149155) 329281
    Elkies28.K28Q027.datum148.translatedRoot Elkies28.K28Q027.datum149.translatedRoot Elkies28.K28Q027.datum150.translatedRoot
    Elkies28.K28Q027.datum148.exponent Elkies28.K28Q027.datum149.exponent Elkies28.K28Q027.datum150.exponent
    Elkies28.K28Q027.datum148.root Elkies28.K28Q027.datum149.root Elkies28.K28Q027.datum150.root
    28365 28366 28367
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum148 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum148 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum149 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum149 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum150 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum150 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28367, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138385) =
      [(28365, 2), (28366, 2), (28367, 2)])

/-- Fully split scalar CSR row 138386, above 329333. -/
theorem row_138386 : ordinaryPi (FullData.A.row (138386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329333) := ⟨Elkies28.K28Q027.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138386 : Fin 149155) 329333
    Elkies28.K28Q027.datum153.translatedRoot Elkies28.K28Q027.datum154.translatedRoot Elkies28.K28Q027.datum155.translatedRoot
    Elkies28.K28Q027.datum153.exponent Elkies28.K28Q027.datum154.exponent Elkies28.K28Q027.datum155.exponent
    Elkies28.K28Q027.datum153.root Elkies28.K28Q027.datum154.root Elkies28.K28Q027.datum155.root
    28370 28371 28372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum153 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum153 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum154 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum154 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum155 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum155 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138386) =
      [(28370, 2), (28371, 2), (28372, 2)])

/-- Fully split scalar CSR row 138387, above 329431. -/
theorem row_138387 : ordinaryPi (FullData.A.row (138387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329431) := ⟨Elkies28.K28Q027.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138387 : Fin 149155) 329431
    Elkies28.K28Q027.datum160.translatedRoot Elkies28.K28Q027.datum161.translatedRoot Elkies28.K28Q027.datum162.translatedRoot
    Elkies28.K28Q027.datum160.exponent Elkies28.K28Q027.datum161.exponent Elkies28.K28Q027.datum162.exponent
    Elkies28.K28Q027.datum160.root Elkies28.K28Q027.datum161.root Elkies28.K28Q027.datum162.root
    28377 28378 28379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum160 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum160 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum161 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum161 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum162 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum162 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138387) =
      [(28377, 2), (28378, 2), (28379, 2)])

/-- Fully split scalar CSR row 138388, above 329503. -/
theorem row_138388 : ordinaryPi (FullData.A.row (138388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329503) := ⟨Elkies28.K28Q027.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138388 : Fin 149155) 329503
    Elkies28.K28Q027.datum165.translatedRoot Elkies28.K28Q027.datum166.translatedRoot Elkies28.K28Q027.datum167.translatedRoot
    Elkies28.K28Q027.datum165.exponent Elkies28.K28Q027.datum166.exponent Elkies28.K28Q027.datum167.exponent
    Elkies28.K28Q027.datum165.root Elkies28.K28Q027.datum166.root Elkies28.K28Q027.datum167.root
    28382 28383 28384
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum165 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum165 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum166 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum166 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum167 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum167 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28384, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138388) =
      [(28382, 2), (28383, 2), (28384, 2)])

/-- Fully split scalar CSR row 138389, above 329551. -/
theorem row_138389 : ordinaryPi (FullData.A.row (138389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329551) := ⟨Elkies28.K28Q027.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138389 : Fin 149155) 329551
    Elkies28.K28Q027.datum169.translatedRoot Elkies28.K28Q027.datum170.translatedRoot Elkies28.K28Q027.datum171.translatedRoot
    Elkies28.K28Q027.datum169.exponent Elkies28.K28Q027.datum170.exponent Elkies28.K28Q027.datum171.exponent
    Elkies28.K28Q027.datum169.root Elkies28.K28Q027.datum170.root Elkies28.K28Q027.datum171.root
    28386 28387 28388
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum169 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum169 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum170 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum170 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum170 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum171 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum171 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum171 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28388, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138389) =
      [(28386, 2), (28387, 2), (28388, 2)])

/-- Fully split scalar CSR row 138390, above 329591. -/
theorem row_138390 : ordinaryPi (FullData.A.row (138390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329591) := ⟨Elkies28.K28Q027.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138390 : Fin 149155) 329591
    Elkies28.K28Q027.datum172.translatedRoot Elkies28.K28Q027.datum173.translatedRoot Elkies28.K28Q027.datum174.translatedRoot
    Elkies28.K28Q027.datum172.exponent Elkies28.K28Q027.datum173.exponent Elkies28.K28Q027.datum174.exponent
    Elkies28.K28Q027.datum172.root Elkies28.K28Q027.datum173.root Elkies28.K28Q027.datum174.root
    28389 28390 28391
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum172 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum172 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum172 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum173 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum173 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum174 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum174 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28391, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138390) =
      [(28389, 2), (28390, 2), (28391, 2)])

/-- Fully split scalar CSR row 138391, above 329597. -/
theorem row_138391 : ordinaryPi (FullData.A.row (138391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329597) := ⟨Elkies28.K28Q027.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138391 : Fin 149155) 329597
    Elkies28.K28Q027.datum175.translatedRoot Elkies28.K28Q027.datum176.translatedRoot Elkies28.K28Q027.datum177.translatedRoot
    Elkies28.K28Q027.datum175.exponent Elkies28.K28Q027.datum176.exponent Elkies28.K28Q027.datum177.exponent
    Elkies28.K28Q027.datum175.root Elkies28.K28Q027.datum176.root Elkies28.K28Q027.datum177.root
    28392 28393 28394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum175 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum175 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum176 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum176 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum177 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum177 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum177 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138391) =
      [(28392, 2), (28393, 2), (28394, 2)])

/-- Fully split scalar CSR row 138392, above 329629. -/
theorem row_138392 : ordinaryPi (FullData.A.row (138392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329629) := ⟨Elkies28.K28Q027.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138392 : Fin 149155) 329629
    Elkies28.K28Q027.datum180.translatedRoot Elkies28.K28Q027.datum181.translatedRoot Elkies28.K28Q027.datum182.translatedRoot
    Elkies28.K28Q027.datum180.exponent Elkies28.K28Q027.datum181.exponent Elkies28.K28Q027.datum182.exponent
    Elkies28.K28Q027.datum180.root Elkies28.K28Q027.datum181.root Elkies28.K28Q027.datum182.root
    28397 28398 28399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum180 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum180 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum181 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum181 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum182 ∈ Elkies28.K28C141.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum182 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138392) =
      [(28397, 2), (28398, 2), (28399, 2)])

/-- Fully split scalar CSR row 138393, above 329773. -/
theorem row_138393 : ordinaryPi (FullData.A.row (138393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329773) := ⟨Elkies28.K28Q027.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138393 : Fin 149155) 329773
    Elkies28.K28Q027.datum191.translatedRoot Elkies28.K28Q027.datum192.translatedRoot Elkies28.K28Q027.datum193.translatedRoot
    Elkies28.K28Q027.datum191.exponent Elkies28.K28Q027.datum192.exponent Elkies28.K28Q027.datum193.exponent
    Elkies28.K28Q027.datum191.root Elkies28.K28Q027.datum192.root Elkies28.K28Q027.datum193.root
    28408 28409 28410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum191 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum191 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum192 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum192 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum193 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum193 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138393) =
      [(28408, 2), (28409, 2), (28410, 2)])

/-- Fully split scalar CSR row 138394, above 329789. -/
theorem row_138394 : ordinaryPi (FullData.A.row (138394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329789) := ⟨Elkies28.K28Q027.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138394 : Fin 149155) 329789
    Elkies28.K28Q027.datum194.translatedRoot Elkies28.K28Q027.datum195.translatedRoot Elkies28.K28Q027.datum196.translatedRoot
    Elkies28.K28Q027.datum194.exponent Elkies28.K28Q027.datum195.exponent Elkies28.K28Q027.datum196.exponent
    Elkies28.K28Q027.datum194.root Elkies28.K28Q027.datum195.root Elkies28.K28Q027.datum196.root
    28411 28412 28413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum194 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum194 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum195 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum195 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum196 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum196 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138394) =
      [(28411, 2), (28412, 2), (28413, 2)])

/-- Fully split scalar CSR row 138395, above 329873. -/
theorem row_138395 : ordinaryPi (FullData.A.row (138395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329873) := ⟨Elkies28.K28Q027.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138395 : Fin 149155) 329873
    Elkies28.K28Q027.datum200.translatedRoot Elkies28.K28Q027.datum201.translatedRoot Elkies28.K28Q027.datum202.translatedRoot
    Elkies28.K28Q027.datum200.exponent Elkies28.K28Q027.datum201.exponent Elkies28.K28Q027.datum202.exponent
    Elkies28.K28Q027.datum200.root Elkies28.K28Q027.datum201.root Elkies28.K28Q027.datum202.root
    28417 28418 28419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum200 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum200 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum201 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum201 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum202 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum202 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138395) =
      [(28417, 2), (28418, 2), (28419, 2)])

/-- Fully split scalar CSR row 138396, above 329969. -/
theorem row_138396 : ordinaryPi (FullData.A.row (138396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 329969) := ⟨Elkies28.K28Q027.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138396 : Fin 149155) 329969
    Elkies28.K28Q027.datum207.translatedRoot Elkies28.K28Q027.datum208.translatedRoot Elkies28.K28Q027.datum209.translatedRoot
    Elkies28.K28Q027.datum207.exponent Elkies28.K28Q027.datum208.exponent Elkies28.K28Q027.datum209.exponent
    Elkies28.K28Q027.datum207.root Elkies28.K28Q027.datum208.root Elkies28.K28Q027.datum209.root
    28424 28425 28426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum207 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum207 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum208 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum208 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum209 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum209 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138396) =
      [(28424, 2), (28425, 2), (28426, 2)])

/-- Fully split scalar CSR row 138397, above 330017. -/
theorem row_138397 : ordinaryPi (FullData.A.row (138397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 330017) := ⟨Elkies28.K28Q027.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138397 : Fin 149155) 330017
    Elkies28.K28Q027.datum212.translatedRoot Elkies28.K28Q027.datum213.translatedRoot Elkies28.K28Q027.datum214.translatedRoot
    Elkies28.K28Q027.datum212.exponent Elkies28.K28Q027.datum213.exponent Elkies28.K28Q027.datum214.exponent
    Elkies28.K28Q027.datum212.root Elkies28.K28Q027.datum213.root Elkies28.K28Q027.datum214.root
    28429 28430 28431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum212 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum212 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum213 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum213 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum214 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum214 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138397) =
      [(28429, 2), (28430, 2), (28431, 2)])

/-- Fully split scalar CSR row 138398, above 330167. -/
theorem row_138398 : ordinaryPi (FullData.A.row (138398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 330167) := ⟨Elkies28.K28Q027.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138398 : Fin 149155) 330167
    Elkies28.K28Q027.datum223.translatedRoot Elkies28.K28Q027.datum224.translatedRoot Elkies28.K28Q027.datum225.translatedRoot
    Elkies28.K28Q027.datum223.exponent Elkies28.K28Q027.datum224.exponent Elkies28.K28Q027.datum225.exponent
    Elkies28.K28Q027.datum223.root Elkies28.K28Q027.datum224.root Elkies28.K28Q027.datum225.root
    28440 28441 28442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum223 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum223 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum224 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum224 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum225 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum225 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138398) =
      [(28440, 2), (28441, 2), (28442, 2)])

/-- Fully split scalar CSR row 138399, above 330203. -/
theorem row_138399 : ordinaryPi (FullData.A.row (138399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 330203) := ⟨Elkies28.K28Q027.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138399 : Fin 149155) 330203
    Elkies28.K28Q027.datum227.translatedRoot Elkies28.K28Q027.datum228.translatedRoot Elkies28.K28Q027.datum229.translatedRoot
    Elkies28.K28Q027.datum227.exponent Elkies28.K28Q027.datum228.exponent Elkies28.K28Q027.datum229.exponent
    Elkies28.K28Q027.datum227.root Elkies28.K28Q027.datum228.root Elkies28.K28Q027.datum229.root
    28444 28445 28446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum227 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum227 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum228 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum228 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum229 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum229 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138399) =
      [(28444, 2), (28445, 2), (28446, 2)])

/-- Fully split scalar CSR row 138400, above 330233. -/
theorem row_138400 : ordinaryPi (FullData.A.row (138400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 330233) := ⟨Elkies28.K28Q027.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138400 : Fin 149155) 330233
    Elkies28.K28Q027.datum232.translatedRoot Elkies28.K28Q027.datum233.translatedRoot Elkies28.K28Q027.datum234.translatedRoot
    Elkies28.K28Q027.datum232.exponent Elkies28.K28Q027.datum233.exponent Elkies28.K28Q027.datum234.exponent
    Elkies28.K28Q027.datum232.root Elkies28.K28Q027.datum233.root Elkies28.K28Q027.datum234.root
    28449 28450 28451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum232 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum232 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum233 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum233 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum234 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum234 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138400) =
      [(28449, 2), (28450, 2), (28451, 2)])

/-- Fully split scalar CSR row 138401, above 330427. -/
theorem row_138401 : ordinaryPi (FullData.A.row (138401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 330427) := ⟨Elkies28.K28Q027.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138401 : Fin 149155) 330427
    Elkies28.K28Q027.datum245.translatedRoot Elkies28.K28Q027.datum246.translatedRoot Elkies28.K28Q027.datum247.translatedRoot
    Elkies28.K28Q027.datum245.exponent Elkies28.K28Q027.datum246.exponent Elkies28.K28Q027.datum247.exponent
    Elkies28.K28Q027.datum245.root Elkies28.K28Q027.datum246.root Elkies28.K28Q027.datum247.root
    28462 28463 28464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum245 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum245 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum246 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum246 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum247 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum247 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum247 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138401) =
      [(28462, 2), (28463, 2), (28464, 2)])

/-- Fully split scalar CSR row 138402, above 330433. -/
theorem row_138402 : ordinaryPi (FullData.A.row (138402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 330433) := ⟨Elkies28.K28Q027.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138402 : Fin 149155) 330433
    Elkies28.K28Q027.datum249.translatedRoot Elkies28.K28Q027.datum250.translatedRoot Elkies28.K28Q027.datum251.translatedRoot
    Elkies28.K28Q027.datum249.exponent Elkies28.K28Q027.datum250.exponent Elkies28.K28Q027.datum251.exponent
    Elkies28.K28Q027.datum249.root Elkies28.K28Q027.datum250.root Elkies28.K28Q027.datum251.root
    28466 28467 28468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum249 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum249 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum250 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum250 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum251 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum251 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138402) =
      [(28466, 2), (28467, 2), (28468, 2)])

/-- Fully split scalar CSR row 138403, above 330439. -/
theorem row_138403 : ordinaryPi (FullData.A.row (138403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 330439) := ⟨Elkies28.K28Q027.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138403 : Fin 149155) 330439
    Elkies28.K28Q027.datum252.translatedRoot Elkies28.K28Q027.datum253.translatedRoot Elkies28.K28Q027.datum254.translatedRoot
    Elkies28.K28Q027.datum252.exponent Elkies28.K28Q027.datum253.exponent Elkies28.K28Q027.datum254.exponent
    Elkies28.K28Q027.datum252.root Elkies28.K28Q027.datum253.root Elkies28.K28Q027.datum254.root
    28469 28470 28471
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum252 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum252 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum253 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum253 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum254 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum254 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28471, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138403) =
      [(28469, 2), (28470, 2), (28471, 2)])

/-- Fully split scalar CSR row 138404, above 330611. -/
theorem row_138404 : ordinaryPi (FullData.A.row (138404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 330611) := ⟨Elkies28.K28Q027.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138404 : Fin 149155) 330611
    Elkies28.K28Q027.datum261.translatedRoot Elkies28.K28Q027.datum262.translatedRoot Elkies28.K28Q027.datum263.translatedRoot
    Elkies28.K28Q027.datum261.exponent Elkies28.K28Q027.datum262.exponent Elkies28.K28Q027.datum263.exponent
    Elkies28.K28Q027.datum261.root Elkies28.K28Q027.datum262.root Elkies28.K28Q027.datum263.root
    28478 28479 28480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum261 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum261 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum262 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum262 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum262 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum263 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum263 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum263 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138404) =
      [(28478, 2), (28479, 2), (28480, 2)])

/-- Fully split scalar CSR row 138405, above 331159. -/
theorem row_138405 : ordinaryPi (FullData.A.row (138405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 331159) := ⟨Elkies28.K28Q027.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138405 : Fin 149155) 331159
    Elkies28.K28Q027.datum286.translatedRoot Elkies28.K28Q027.datum287.translatedRoot Elkies28.K28Q027.datum288.translatedRoot
    Elkies28.K28Q027.datum286.exponent Elkies28.K28Q027.datum287.exponent Elkies28.K28Q027.datum288.exponent
    Elkies28.K28Q027.datum286.root Elkies28.K28Q027.datum287.root Elkies28.K28Q027.datum288.root
    28503 28504 28505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum286 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum286 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum287 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum287 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum287 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum288 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum288 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138405) =
      [(28503, 2), (28504, 2), (28505, 2)])

/-- Fully split scalar CSR row 138406, above 331213. -/
theorem row_138406 : ordinaryPi (FullData.A.row (138406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 331213) := ⟨Elkies28.K28Q027.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138406 : Fin 149155) 331213
    Elkies28.K28Q027.datum290.translatedRoot Elkies28.K28Q027.datum291.translatedRoot Elkies28.K28Q027.datum292.translatedRoot
    Elkies28.K28Q027.datum290.exponent Elkies28.K28Q027.datum291.exponent Elkies28.K28Q027.datum292.exponent
    Elkies28.K28Q027.datum290.root Elkies28.K28Q027.datum291.root Elkies28.K28Q027.datum292.root
    28507 28508 28509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum290 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum290 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum291 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum291 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum292 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum292 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138406) =
      [(28507, 2), (28508, 2), (28509, 2)])

/-- Fully split scalar CSR row 138407, above 331489. -/
theorem row_138407 : ordinaryPi (FullData.A.row (138407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 331489) := ⟨Elkies28.K28Q027.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138407 : Fin 149155) 331489
    Elkies28.K28Q027.datum304.translatedRoot Elkies28.K28Q027.datum305.translatedRoot Elkies28.K28Q027.datum306.translatedRoot
    Elkies28.K28Q027.datum304.exponent Elkies28.K28Q027.datum305.exponent Elkies28.K28Q027.datum306.exponent
    Elkies28.K28Q027.datum304.root Elkies28.K28Q027.datum305.root Elkies28.K28Q027.datum306.root
    28521 28522 28523
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum304 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum304 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum305 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum305 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum306 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum306 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28523, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138407) =
      [(28521, 2), (28522, 2), (28523, 2)])

/-- Fully split scalar CSR row 138408, above 331523. -/
theorem row_138408 : ordinaryPi (FullData.A.row (138408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 331523) := ⟨Elkies28.K28Q027.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138408 : Fin 149155) 331523
    Elkies28.K28Q027.datum309.translatedRoot Elkies28.K28Q027.datum310.translatedRoot Elkies28.K28Q027.datum311.translatedRoot
    Elkies28.K28Q027.datum309.exponent Elkies28.K28Q027.datum310.exponent Elkies28.K28Q027.datum311.exponent
    Elkies28.K28Q027.datum309.root Elkies28.K28Q027.datum310.root Elkies28.K28Q027.datum311.root
    28526 28527 28528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum309 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum309 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum310 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum310 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum311 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum311 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum311 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138408) =
      [(28526, 2), (28527, 2), (28528, 2)])

/-- Fully split scalar CSR row 138409, above 331537. -/
theorem row_138409 : ordinaryPi (FullData.A.row (138409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 331537) := ⟨Elkies28.K28Q027.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138409 : Fin 149155) 331537
    Elkies28.K28Q027.datum312.translatedRoot Elkies28.K28Q027.datum313.translatedRoot Elkies28.K28Q027.datum314.translatedRoot
    Elkies28.K28Q027.datum312.exponent Elkies28.K28Q027.datum313.exponent Elkies28.K28Q027.datum314.exponent
    Elkies28.K28Q027.datum312.root Elkies28.K28Q027.datum313.root Elkies28.K28Q027.datum314.root
    28529 28530 28531
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum312 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum312 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum312 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum313 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum313 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum314 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum314 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28531, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138409) =
      [(28529, 2), (28530, 2), (28531, 2)])

/-- Fully split scalar CSR row 138410, above 331547. -/
theorem row_138410 : ordinaryPi (FullData.A.row (138410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 331547) := ⟨Elkies28.K28Q027.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138410 : Fin 149155) 331547
    Elkies28.K28Q027.datum315.translatedRoot Elkies28.K28Q027.datum316.translatedRoot Elkies28.K28Q027.datum317.translatedRoot
    Elkies28.K28Q027.datum315.exponent Elkies28.K28Q027.datum316.exponent Elkies28.K28Q027.datum317.exponent
    Elkies28.K28Q027.datum315.root Elkies28.K28Q027.datum316.root Elkies28.K28Q027.datum317.root
    28532 28533 28534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum315 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum315 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum316 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum316 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum317 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum317 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138410) =
      [(28532, 2), (28533, 2), (28534, 2)])

/-- Fully split scalar CSR row 138411, above 331577. -/
theorem row_138411 : ordinaryPi (FullData.A.row (138411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 331577) := ⟨Elkies28.K28Q027.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138411 : Fin 149155) 331577
    Elkies28.K28Q027.datum320.translatedRoot Elkies28.K28Q027.datum321.translatedRoot Elkies28.K28Q027.datum322.translatedRoot
    Elkies28.K28Q027.datum320.exponent Elkies28.K28Q027.datum321.exponent Elkies28.K28Q027.datum322.exponent
    Elkies28.K28Q027.datum320.root Elkies28.K28Q027.datum321.root Elkies28.K28Q027.datum322.root
    28537 28538 28539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum320 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum320 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum321 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum321 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum322 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum322 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138411) =
      [(28537, 2), (28538, 2), (28539, 2)])

/-- Fully split scalar CSR row 138412, above 331579. -/
theorem row_138412 : ordinaryPi (FullData.A.row (138412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 331579) := ⟨Elkies28.K28Q027.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138412 : Fin 149155) 331579
    Elkies28.K28Q027.datum323.translatedRoot Elkies28.K28Q027.datum324.translatedRoot Elkies28.K28Q027.datum325.translatedRoot
    Elkies28.K28Q027.datum323.exponent Elkies28.K28Q027.datum324.exponent Elkies28.K28Q027.datum325.exponent
    Elkies28.K28Q027.datum323.root Elkies28.K28Q027.datum324.root Elkies28.K28Q027.datum325.root
    28540 28541 28542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum323 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum323 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum324 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum324 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum325 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum325 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138412) =
      [(28540, 2), (28541, 2), (28542, 2)])

/-- Fully split scalar CSR row 138413, above 331613. -/
theorem row_138413 : ordinaryPi (FullData.A.row (138413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 331613) := ⟨Elkies28.K28Q027.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138413 : Fin 149155) 331613
    Elkies28.K28Q027.datum327.translatedRoot Elkies28.K28Q027.datum328.translatedRoot Elkies28.K28Q027.datum329.translatedRoot
    Elkies28.K28Q027.datum327.exponent Elkies28.K28Q027.datum328.exponent Elkies28.K28Q027.datum329.exponent
    Elkies28.K28Q027.datum327.root Elkies28.K28Q027.datum328.root Elkies28.K28Q027.datum329.root
    28544 28545 28546
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum327 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum327 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum328 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum328 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum329 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum329 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28546, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138413) =
      [(28544, 2), (28545, 2), (28546, 2)])

/-- Fully split scalar CSR row 138414, above 331777. -/
theorem row_138414 : ordinaryPi (FullData.A.row (138414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 331777) := ⟨Elkies28.K28Q027.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138414 : Fin 149155) 331777
    Elkies28.K28Q027.datum336.translatedRoot Elkies28.K28Q027.datum337.translatedRoot Elkies28.K28Q027.datum338.translatedRoot
    Elkies28.K28Q027.datum336.exponent Elkies28.K28Q027.datum337.exponent Elkies28.K28Q027.datum338.exponent
    Elkies28.K28Q027.datum336.root Elkies28.K28Q027.datum337.root Elkies28.K28Q027.datum338.root
    28553 28554 28555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum336 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum336 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum337 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum337 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum338 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum338 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138414) =
      [(28553, 2), (28554, 2), (28555, 2)])

/-- Fully split scalar CSR row 138415, above 331997. -/
theorem row_138415 : ordinaryPi (FullData.A.row (138415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 331997) := ⟨Elkies28.K28Q027.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138415 : Fin 149155) 331997
    Elkies28.K28Q027.datum348.translatedRoot Elkies28.K28Q027.datum349.translatedRoot Elkies28.K28Q027.datum350.translatedRoot
    Elkies28.K28Q027.datum348.exponent Elkies28.K28Q027.datum349.exponent Elkies28.K28Q027.datum350.exponent
    Elkies28.K28Q027.datum348.root Elkies28.K28Q027.datum349.root Elkies28.K28Q027.datum350.root
    28565 28566 28567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum348 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum348 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum349 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum349 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum350 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum350 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138415) =
      [(28565, 2), (28566, 2), (28567, 2)])

/-- Fully split scalar CSR row 138416, above 332147. -/
theorem row_138416 : ordinaryPi (FullData.A.row (138416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 332147) := ⟨Elkies28.K28Q027.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138416 : Fin 149155) 332147
    Elkies28.K28Q027.datum354.translatedRoot Elkies28.K28Q027.datum355.translatedRoot Elkies28.K28Q027.datum356.translatedRoot
    Elkies28.K28Q027.datum354.exponent Elkies28.K28Q027.datum355.exponent Elkies28.K28Q027.datum356.exponent
    Elkies28.K28Q027.datum354.root Elkies28.K28Q027.datum355.root Elkies28.K28Q027.datum356.root
    28571 28572 28573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum354 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum354 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum355 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum355 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum356 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum356 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138416) =
      [(28571, 2), (28572, 2), (28573, 2)])

/-- Fully split scalar CSR row 138417, above 332201. -/
theorem row_138417 : ordinaryPi (FullData.A.row (138417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 332201) := ⟨Elkies28.K28Q027.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138417 : Fin 149155) 332201
    Elkies28.K28Q027.datum360.translatedRoot Elkies28.K28Q027.datum361.translatedRoot Elkies28.K28Q027.datum362.translatedRoot
    Elkies28.K28Q027.datum360.exponent Elkies28.K28Q027.datum361.exponent Elkies28.K28Q027.datum362.exponent
    Elkies28.K28Q027.datum360.root Elkies28.K28Q027.datum361.root Elkies28.K28Q027.datum362.root
    28577 28578 28579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum360 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum360 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum361 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum361 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum362 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum362 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138417) =
      [(28577, 2), (28578, 2), (28579, 2)])

/-- Fully split scalar CSR row 138418, above 332221. -/
theorem row_138418 : ordinaryPi (FullData.A.row (138418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 332221) := ⟨Elkies28.K28Q027.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138418 : Fin 149155) 332221
    Elkies28.K28Q027.datum366.translatedRoot Elkies28.K28Q027.datum367.translatedRoot Elkies28.K28Q027.datum368.translatedRoot
    Elkies28.K28Q027.datum366.exponent Elkies28.K28Q027.datum367.exponent Elkies28.K28Q027.datum368.exponent
    Elkies28.K28Q027.datum366.root Elkies28.K28Q027.datum367.root Elkies28.K28Q027.datum368.root
    28583 28584 28585
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum366 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum366 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum367 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum367 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum368 ∈ Elkies28.K28C142.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum368 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28585, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138418) =
      [(28583, 2), (28584, 2), (28585, 2)])

/-- Fully split scalar CSR row 138419, above 332509. -/
theorem row_138419 : ordinaryPi (FullData.A.row (138419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 332509) := ⟨Elkies28.K28Q027.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138419 : Fin 149155) 332509
    Elkies28.K28Q027.datum384.translatedRoot Elkies28.K28Q027.datum385.translatedRoot Elkies28.K28Q027.datum386.translatedRoot
    Elkies28.K28Q027.datum384.exponent Elkies28.K28Q027.datum385.exponent Elkies28.K28Q027.datum386.exponent
    Elkies28.K28Q027.datum384.root Elkies28.K28Q027.datum385.root Elkies28.K28Q027.datum386.root
    28601 28602 28603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum384 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum384 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum385 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum385 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum386 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum386 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138419) =
      [(28601, 2), (28602, 2), (28603, 2)])

/-- Fully split scalar CSR row 138420, above 332567. -/
theorem row_138420 : ordinaryPi (FullData.A.row (138420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 332567) := ⟨Elkies28.K28Q027.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138420 : Fin 149155) 332567
    Elkies28.K28Q027.datum388.translatedRoot Elkies28.K28Q027.datum389.translatedRoot Elkies28.K28Q027.datum390.translatedRoot
    Elkies28.K28Q027.datum388.exponent Elkies28.K28Q027.datum389.exponent Elkies28.K28Q027.datum390.exponent
    Elkies28.K28Q027.datum388.root Elkies28.K28Q027.datum389.root Elkies28.K28Q027.datum390.root
    28605 28606 28607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum388 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum388 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum389 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum389 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum390 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum390 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138420) =
      [(28605, 2), (28606, 2), (28607, 2)])

/-- Fully split scalar CSR row 138421, above 332569. -/
theorem row_138421 : ordinaryPi (FullData.A.row (138421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 332569) := ⟨Elkies28.K28Q027.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138421 : Fin 149155) 332569
    Elkies28.K28Q027.datum391.translatedRoot Elkies28.K28Q027.datum392.translatedRoot Elkies28.K28Q027.datum393.translatedRoot
    Elkies28.K28Q027.datum391.exponent Elkies28.K28Q027.datum392.exponent Elkies28.K28Q027.datum393.exponent
    Elkies28.K28Q027.datum391.root Elkies28.K28Q027.datum392.root Elkies28.K28Q027.datum393.root
    28608 28609 28610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum391 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum391 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum392 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum392 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum393 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum393 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138421) =
      [(28608, 2), (28609, 2), (28610, 2)])

/-- Fully split scalar CSR row 138422, above 332711. -/
theorem row_138422 : ordinaryPi (FullData.A.row (138422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 332711) := ⟨Elkies28.K28Q027.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138422 : Fin 149155) 332711
    Elkies28.K28Q027.datum399.translatedRoot Elkies28.K28Q028.datum000.translatedRoot Elkies28.K28Q028.datum001.translatedRoot
    Elkies28.K28Q027.datum399.exponent Elkies28.K28Q028.datum000.exponent Elkies28.K28Q028.datum001.exponent
    Elkies28.K28Q027.datum399.root Elkies28.K28Q028.datum000.root Elkies28.K28Q028.datum001.root
    28616 28617 28618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum399 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum399 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum000 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum000 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum001 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum001 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138422) =
      [(28616, 2), (28617, 2), (28618, 2)])

/-- Fully split scalar CSR row 138423, above 332837. -/
theorem row_138423 : ordinaryPi (FullData.A.row (138423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 332837) := ⟨Elkies28.K28Q028.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138423 : Fin 149155) 332837
    Elkies28.K28Q028.datum005.translatedRoot Elkies28.K28Q028.datum006.translatedRoot Elkies28.K28Q028.datum007.translatedRoot
    Elkies28.K28Q028.datum005.exponent Elkies28.K28Q028.datum006.exponent Elkies28.K28Q028.datum007.exponent
    Elkies28.K28Q028.datum005.root Elkies28.K28Q028.datum006.root Elkies28.K28Q028.datum007.root
    28622 28623 28624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum005 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum005 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum006 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum006 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum007 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum007 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138423) =
      [(28622, 2), (28623, 2), (28624, 2)])

/-- Fully split scalar CSR row 138424, above 333227. -/
theorem row_138424 : ordinaryPi (FullData.A.row (138424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 333227) := ⟨Elkies28.K28Q028.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138424 : Fin 149155) 333227
    Elkies28.K28Q028.datum023.translatedRoot Elkies28.K28Q028.datum024.translatedRoot Elkies28.K28Q028.datum025.translatedRoot
    Elkies28.K28Q028.datum023.exponent Elkies28.K28Q028.datum024.exponent Elkies28.K28Q028.datum025.exponent
    Elkies28.K28Q028.datum023.root Elkies28.K28Q028.datum024.root Elkies28.K28Q028.datum025.root
    28640 28641 28642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum023 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum023 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum024 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum024 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum025 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum025 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138424) =
      [(28640, 2), (28641, 2), (28642, 2)])

/-- Fully split scalar CSR row 138425, above 333323. -/
theorem row_138425 : ordinaryPi (FullData.A.row (138425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 333323) := ⟨Elkies28.K28Q028.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138425 : Fin 149155) 333323
    Elkies28.K28Q028.datum030.translatedRoot Elkies28.K28Q028.datum031.translatedRoot Elkies28.K28Q028.datum032.translatedRoot
    Elkies28.K28Q028.datum030.exponent Elkies28.K28Q028.datum031.exponent Elkies28.K28Q028.datum032.exponent
    Elkies28.K28Q028.datum030.root Elkies28.K28Q028.datum031.root Elkies28.K28Q028.datum032.root
    28647 28648 28649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum030 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum030 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum031 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum031 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum032 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum032 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138425) =
      [(28647, 2), (28648, 2), (28649, 2)])

/-- Fully split scalar CSR row 138426, above 333427. -/
theorem row_138426 : ordinaryPi (FullData.A.row (138426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 333427) := ⟨Elkies28.K28Q028.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138426 : Fin 149155) 333427
    Elkies28.K28Q028.datum039.translatedRoot Elkies28.K28Q028.datum040.translatedRoot Elkies28.K28Q028.datum041.translatedRoot
    Elkies28.K28Q028.datum039.exponent Elkies28.K28Q028.datum040.exponent Elkies28.K28Q028.datum041.exponent
    Elkies28.K28Q028.datum039.root Elkies28.K28Q028.datum040.root Elkies28.K28Q028.datum041.root
    28656 28657 28658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum039 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum039 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum040 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum040 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum041 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum041 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum041 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138426) =
      [(28656, 2), (28657, 2), (28658, 2)])

/-- Fully split scalar CSR row 138427, above 333679. -/
theorem row_138427 : ordinaryPi (FullData.A.row (138427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 333679) := ⟨Elkies28.K28Q028.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138427 : Fin 149155) 333679
    Elkies28.K28Q028.datum054.translatedRoot Elkies28.K28Q028.datum055.translatedRoot Elkies28.K28Q028.datum056.translatedRoot
    Elkies28.K28Q028.datum054.exponent Elkies28.K28Q028.datum055.exponent Elkies28.K28Q028.datum056.exponent
    Elkies28.K28Q028.datum054.root Elkies28.K28Q028.datum055.root Elkies28.K28Q028.datum056.root
    28671 28672 28673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum054 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum054 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum055 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum055 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum056 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum056 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138427) =
      [(28671, 2), (28672, 2), (28673, 2)])

/-- Fully split scalar CSR row 138428, above 333701. -/
theorem row_138428 : ordinaryPi (FullData.A.row (138428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 333701) := ⟨Elkies28.K28Q028.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138428 : Fin 149155) 333701
    Elkies28.K28Q028.datum057.translatedRoot Elkies28.K28Q028.datum058.translatedRoot Elkies28.K28Q028.datum059.translatedRoot
    Elkies28.K28Q028.datum057.exponent Elkies28.K28Q028.datum058.exponent Elkies28.K28Q028.datum059.exponent
    Elkies28.K28Q028.datum057.root Elkies28.K28Q028.datum058.root Elkies28.K28Q028.datum059.root
    28674 28675 28676
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum057 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum057 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum058 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum058 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum059 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum059 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28676, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138428) =
      [(28674, 2), (28675, 2), (28676, 2)])

/-- Fully split scalar CSR row 138429, above 333721. -/
theorem row_138429 : ordinaryPi (FullData.A.row (138429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 333721) := ⟨Elkies28.K28Q028.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138429 : Fin 149155) 333721
    Elkies28.K28Q028.datum061.translatedRoot Elkies28.K28Q028.datum062.translatedRoot Elkies28.K28Q028.datum063.translatedRoot
    Elkies28.K28Q028.datum061.exponent Elkies28.K28Q028.datum062.exponent Elkies28.K28Q028.datum063.exponent
    Elkies28.K28Q028.datum061.root Elkies28.K28Q028.datum062.root Elkies28.K28Q028.datum063.root
    28678 28679 28680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum061 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum061 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum062 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum062 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum063 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum063 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138429) =
      [(28678, 2), (28679, 2), (28680, 2)])

/-- Fully split scalar CSR row 138430, above 333997. -/
theorem row_138430 : ordinaryPi (FullData.A.row (138430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 333997) := ⟨Elkies28.K28Q028.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138430 : Fin 149155) 333997
    Elkies28.K28Q028.datum079.translatedRoot Elkies28.K28Q028.datum080.translatedRoot Elkies28.K28Q028.datum081.translatedRoot
    Elkies28.K28Q028.datum079.exponent Elkies28.K28Q028.datum080.exponent Elkies28.K28Q028.datum081.exponent
    Elkies28.K28Q028.datum079.root Elkies28.K28Q028.datum080.root Elkies28.K28Q028.datum081.root
    28696 28697 28698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum079 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum079 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum080 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum080 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum081 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum081 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138430) =
      [(28696, 2), (28697, 2), (28698, 2)])

/-- Fully split scalar CSR row 138431, above 334133. -/
theorem row_138431 : ordinaryPi (FullData.A.row (138431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 334133) := ⟨Elkies28.K28Q028.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138431 : Fin 149155) 334133
    Elkies28.K28Q028.datum086.translatedRoot Elkies28.K28Q028.datum087.translatedRoot Elkies28.K28Q028.datum088.translatedRoot
    Elkies28.K28Q028.datum086.exponent Elkies28.K28Q028.datum087.exponent Elkies28.K28Q028.datum088.exponent
    Elkies28.K28Q028.datum086.root Elkies28.K28Q028.datum087.root Elkies28.K28Q028.datum088.root
    28703 28704 28705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum086 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum086 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum087 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum087 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum087 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum088 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum088 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138431) =
      [(28703, 2), (28704, 2), (28705, 2)])

/-- Fully split scalar CSR row 138432, above 334171. -/
theorem row_138432 : ordinaryPi (FullData.A.row (138432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 334171) := ⟨Elkies28.K28Q028.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138432 : Fin 149155) 334171
    Elkies28.K28Q028.datum090.translatedRoot Elkies28.K28Q028.datum091.translatedRoot Elkies28.K28Q028.datum092.translatedRoot
    Elkies28.K28Q028.datum090.exponent Elkies28.K28Q028.datum091.exponent Elkies28.K28Q028.datum092.exponent
    Elkies28.K28Q028.datum090.root Elkies28.K28Q028.datum091.root Elkies28.K28Q028.datum092.root
    28707 28708 28709
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum090 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum090 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum091 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum091 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum092 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum092 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28709, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138432) =
      [(28707, 2), (28708, 2), (28709, 2)])

/-- Fully split scalar CSR row 138433, above 334289. -/
theorem row_138433 : ordinaryPi (FullData.A.row (138433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 334289) := ⟨Elkies28.K28Q028.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138433 : Fin 149155) 334289
    Elkies28.K28Q028.datum095.translatedRoot Elkies28.K28Q028.datum096.translatedRoot Elkies28.K28Q028.datum097.translatedRoot
    Elkies28.K28Q028.datum095.exponent Elkies28.K28Q028.datum096.exponent Elkies28.K28Q028.datum097.exponent
    Elkies28.K28Q028.datum095.root Elkies28.K28Q028.datum096.root Elkies28.K28Q028.datum097.root
    28712 28713 28714
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum095 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum095 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum096 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum096 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum097 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum097 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28714, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138433) =
      [(28712, 2), (28713, 2), (28714, 2)])

/-- Fully split scalar CSR row 138434, above 334429. -/
theorem row_138434 : ordinaryPi (FullData.A.row (138434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 334429) := ⟨Elkies28.K28Q028.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138434 : Fin 149155) 334429
    Elkies28.K28Q028.datum108.translatedRoot Elkies28.K28Q028.datum109.translatedRoot Elkies28.K28Q028.datum110.translatedRoot
    Elkies28.K28Q028.datum108.exponent Elkies28.K28Q028.datum109.exponent Elkies28.K28Q028.datum110.exponent
    Elkies28.K28Q028.datum108.root Elkies28.K28Q028.datum109.root Elkies28.K28Q028.datum110.root
    28725 28726 28727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum108 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum108 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum109 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum109 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum110 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum110 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138434) =
      [(28725, 2), (28726, 2), (28727, 2)])

/-- Fully split scalar CSR row 138435, above 334487. -/
theorem row_138435 : ordinaryPi (FullData.A.row (138435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 334487) := ⟨Elkies28.K28Q028.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138435 : Fin 149155) 334487
    Elkies28.K28Q028.datum111.translatedRoot Elkies28.K28Q028.datum112.translatedRoot Elkies28.K28Q028.datum113.translatedRoot
    Elkies28.K28Q028.datum111.exponent Elkies28.K28Q028.datum112.exponent Elkies28.K28Q028.datum113.exponent
    Elkies28.K28Q028.datum111.root Elkies28.K28Q028.datum112.root Elkies28.K28Q028.datum113.root
    28728 28729 28730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum111 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum111 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum112 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum112 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum113 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum113 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138435) =
      [(28728, 2), (28729, 2), (28730, 2)])

/-- Fully split scalar CSR row 138436, above 334493. -/
theorem row_138436 : ordinaryPi (FullData.A.row (138436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 334493) := ⟨Elkies28.K28Q028.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138436 : Fin 149155) 334493
    Elkies28.K28Q028.datum114.translatedRoot Elkies28.K28Q028.datum115.translatedRoot Elkies28.K28Q028.datum116.translatedRoot
    Elkies28.K28Q028.datum114.exponent Elkies28.K28Q028.datum115.exponent Elkies28.K28Q028.datum116.exponent
    Elkies28.K28Q028.datum114.root Elkies28.K28Q028.datum115.root Elkies28.K28Q028.datum116.root
    28731 28732 28733
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum114 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum114 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum115 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum115 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum116 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum116 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28733, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138436) =
      [(28731, 2), (28732, 2), (28733, 2)])

/-- Fully split scalar CSR row 138437, above 334541. -/
theorem row_138437 : ordinaryPi (FullData.A.row (138437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 334541) := ⟨Elkies28.K28Q028.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138437 : Fin 149155) 334541
    Elkies28.K28Q028.datum119.translatedRoot Elkies28.K28Q028.datum120.translatedRoot Elkies28.K28Q028.datum121.translatedRoot
    Elkies28.K28Q028.datum119.exponent Elkies28.K28Q028.datum120.exponent Elkies28.K28Q028.datum121.exponent
    Elkies28.K28Q028.datum119.root Elkies28.K28Q028.datum120.root Elkies28.K28Q028.datum121.root
    28736 28737 28738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum119 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum119 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum119 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum120 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum120 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum121 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum121 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138437) =
      [(28736, 2), (28737, 2), (28738, 2)])

/-- Fully split scalar CSR row 138438, above 334561. -/
theorem row_138438 : ordinaryPi (FullData.A.row (138438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 334561) := ⟨Elkies28.K28Q028.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138438 : Fin 149155) 334561
    Elkies28.K28Q028.datum123.translatedRoot Elkies28.K28Q028.datum124.translatedRoot Elkies28.K28Q028.datum125.translatedRoot
    Elkies28.K28Q028.datum123.exponent Elkies28.K28Q028.datum124.exponent Elkies28.K28Q028.datum125.exponent
    Elkies28.K28Q028.datum123.root Elkies28.K28Q028.datum124.root Elkies28.K28Q028.datum125.root
    28740 28741 28742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum123 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum123 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum124 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum124 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum125 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum125 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138438) =
      [(28740, 2), (28741, 2), (28742, 2)])

/-- Fully split scalar CSR row 138439, above 334619. -/
theorem row_138439 : ordinaryPi (FullData.A.row (138439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 334619) := ⟨Elkies28.K28Q028.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138439 : Fin 149155) 334619
    Elkies28.K28Q028.datum127.translatedRoot Elkies28.K28Q028.datum128.translatedRoot Elkies28.K28Q028.datum129.translatedRoot
    Elkies28.K28Q028.datum127.exponent Elkies28.K28Q028.datum128.exponent Elkies28.K28Q028.datum129.exponent
    Elkies28.K28Q028.datum127.root Elkies28.K28Q028.datum128.root Elkies28.K28Q028.datum129.root
    28744 28745 28746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum127 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum127 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum128 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum128 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum129 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum129 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138439) =
      [(28744, 2), (28745, 2), (28746, 2)])

/-- Fully split scalar CSR row 138440, above 334963. -/
theorem row_138440 : ordinaryPi (FullData.A.row (138440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 334963) := ⟨Elkies28.K28Q028.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138440 : Fin 149155) 334963
    Elkies28.K28Q028.datum144.translatedRoot Elkies28.K28Q028.datum145.translatedRoot Elkies28.K28Q028.datum146.translatedRoot
    Elkies28.K28Q028.datum144.exponent Elkies28.K28Q028.datum145.exponent Elkies28.K28Q028.datum146.exponent
    Elkies28.K28Q028.datum144.root Elkies28.K28Q028.datum145.root Elkies28.K28Q028.datum146.root
    28761 28762 28763
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum144 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum144 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum145 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum145 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum146 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum146 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28763, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138440) =
      [(28761, 2), (28762, 2), (28763, 2)])

/-- Fully split scalar CSR row 138441, above 335009. -/
theorem row_138441 : ordinaryPi (FullData.A.row (138441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335009) := ⟨Elkies28.K28Q028.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138441 : Fin 149155) 335009
    Elkies28.K28Q028.datum149.translatedRoot Elkies28.K28Q028.datum150.translatedRoot Elkies28.K28Q028.datum151.translatedRoot
    Elkies28.K28Q028.datum149.exponent Elkies28.K28Q028.datum150.exponent Elkies28.K28Q028.datum151.exponent
    Elkies28.K28Q028.datum149.root Elkies28.K28Q028.datum150.root Elkies28.K28Q028.datum151.root
    28766 28767 28768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum149 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum149 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum150 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum150 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum151 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum151 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138441) =
      [(28766, 2), (28767, 2), (28768, 2)])

/-- Fully split scalar CSR row 138442, above 335113. -/
theorem row_138442 : ordinaryPi (FullData.A.row (138442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335113) := ⟨Elkies28.K28Q028.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138442 : Fin 149155) 335113
    Elkies28.K28Q028.datum158.translatedRoot Elkies28.K28Q028.datum159.translatedRoot Elkies28.K28Q028.datum160.translatedRoot
    Elkies28.K28Q028.datum158.exponent Elkies28.K28Q028.datum159.exponent Elkies28.K28Q028.datum160.exponent
    Elkies28.K28Q028.datum158.root Elkies28.K28Q028.datum159.root Elkies28.K28Q028.datum160.root
    28775 28776 28777
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum158 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum158 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum159 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum159 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum160 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum160 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28777, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138442) =
      [(28775, 2), (28776, 2), (28777, 2)])

/-- Fully split scalar CSR row 138443, above 335161. -/
theorem row_138443 : ordinaryPi (FullData.A.row (138443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335161) := ⟨Elkies28.K28Q028.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138443 : Fin 149155) 335161
    Elkies28.K28Q028.datum162.translatedRoot Elkies28.K28Q028.datum163.translatedRoot Elkies28.K28Q028.datum164.translatedRoot
    Elkies28.K28Q028.datum162.exponent Elkies28.K28Q028.datum163.exponent Elkies28.K28Q028.datum164.exponent
    Elkies28.K28Q028.datum162.root Elkies28.K28Q028.datum163.root Elkies28.K28Q028.datum164.root
    28779 28780 28781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum162 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum162 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum163 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum163 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum164 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum164 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138443) =
      [(28779, 2), (28780, 2), (28781, 2)])

/-- Fully split scalar CSR row 138444, above 335249. -/
theorem row_138444 : ordinaryPi (FullData.A.row (138444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335249) := ⟨Elkies28.K28Q028.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138444 : Fin 149155) 335249
    Elkies28.K28Q028.datum169.translatedRoot Elkies28.K28Q028.datum170.translatedRoot Elkies28.K28Q028.datum171.translatedRoot
    Elkies28.K28Q028.datum169.exponent Elkies28.K28Q028.datum170.exponent Elkies28.K28Q028.datum171.exponent
    Elkies28.K28Q028.datum169.root Elkies28.K28Q028.datum170.root Elkies28.K28Q028.datum171.root
    28786 28787 28788
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum169 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum169 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum170 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum170 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum170 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum171 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum171 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum171 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28788, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138444) =
      [(28786, 2), (28787, 2), (28788, 2)])

/-- Fully split scalar CSR row 138445, above 335299. -/
theorem row_138445 : ordinaryPi (FullData.A.row (138445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 335299) := ⟨Elkies28.K28Q028.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138445 : Fin 149155) 335299
    Elkies28.K28Q028.datum174.translatedRoot Elkies28.K28Q028.datum175.translatedRoot Elkies28.K28Q028.datum176.translatedRoot
    Elkies28.K28Q028.datum174.exponent Elkies28.K28Q028.datum175.exponent Elkies28.K28Q028.datum176.exponent
    Elkies28.K28Q028.datum174.root Elkies28.K28Q028.datum175.root Elkies28.K28Q028.datum176.root
    28791 28792 28793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum174 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum174 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum175 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum175 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum176 ∈ Elkies28.K28C143.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum176 ∈ Elkies28.K28T00N017.rawData := by
        rw [Elkies28.K28T00N017.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨28793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138445) =
      [(28791, 2), (28792, 2), (28793, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
